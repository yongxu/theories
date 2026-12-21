"""A current line number and a short name can both point to the wrong thing."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from mirror import choice, choice_examples, replies, response
from wen.bridges import replay_audit_citations as audit


class AuditReplay(unittest.TestCase):
    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name).resolve()
        self.rel = 'formal/Dao/Core/Logic/Note.lean'
        self.link = '[`独 ⊭`](../' + self.rel + '#L2)'
        self.old = 'namespace Dao.Core.Note\ntheorem A.rule : True := trivial\nend Dao.Core.Note\n'
        self.current = ('namespace Dao.Core.Logic.Note\n'
                        'theorem B.rule : True := trivial\n'
                        'theorem A.rule : False → True := fun _ => trivial\n'
                        'end Dao.Core.Logic.Note\n')
        stub = patch.object(audit, 'show', side_effect=self.snapshot)
        stub.start()
        self.addCleanup(stub.stop)

    def snapshot(self, rev, path):
        return {(audit.READ, str(audit.DOC)): self.link,
                (audit.READ, self.rel): self.current,
                (audit.OLD, 'formal/Dao/Core/Note.lean'): self.old}[rev, str(path)].encode()

    def test_find_original_target_despite_uninformative_label_and_duplicate_short_name(self):
        data, counts = audit.replay(self.root)
        self.assertEqual(counts, {'unknown': 1})
        item, = data['items']
        self.assertIn('B.rule', item['landed'])
        self.assertEqual(item['after']['line'], 3)
        self.assertEqual(item['after']['name'], 'Dao.Core.Logic.Note.A.rule')
        self.assertNotEqual(item['before']['header'], item['after']['header'])

    def test_conflicting_label_blocks_reuse(self):
        self.link = self.link.replace('独 ⊭', 'B.rule')
        with self.assertRaisesRegex(ValueError, '所指不同'):
            audit.replay(self.root)

    def test_short_name_match_cannot_replace_a_missing_target(self):
        self.current = self.current.replace('A.rule', 'A.unrelated')
        with self.assertRaisesRegex(ValueError, '无法唯一确认'):
            audit.replay(self.root)

    def test_old_proof_line_is_not_a_declaration(self):
        self.link = self.link.replace('#L2', '#L3')
        with self.assertRaisesRegex(ValueError, '原声明'):
            audit.replay(self.root)

    def test_relocating_every_citation_can_hide_the_loss_of_a_choice(self):
        bundle = audit.citation_choices(json.loads(audit.WIRE.read_bytes()))
        replay = response.evaluate(bundle)['replay']
        self.assertEqual(len(replay), 27)
        self.assertTrue(all(r['output'] == 'reread' and r['status'] == 'correct' for r in replay))
        result = choice.compare(bundle)
        self.assertEqual(result['kind'], 'lost')
        self.assertIn('l108_c77', result['lost']['rows'])
        self.assertEqual(result['restore'], {'kind': 'try', 'sets': [['changed']]})
        bundle['current']['visible'].append('changed')
        self.assertEqual(choice.compare(bundle)['kind'], 'same')

    def test_two_unusable_demonstrations_can_yield_a_usable_combination(self):
        bundle = audit.citation_choices(json.loads(audit.WIRE.read_bytes()))
        observed = bundle['current']
        original = choice_examples.exercise(bundle, 'copy')
        self.assertEqual((original['count'], original['total']), (2, 4))
        rereads = lambda p: list(p.values()).count('reread')
        self.assertCountEqual([rereads(p) for p in original['examples']], [22, 6])
        proposed = original['combined']
        self.assertTrue(proposed['new'])
        self.assertEqual(rereads(proposed['policy']), 1)
        self.assertEqual(proposed['policy']['l108_c77'], 'reread')
        self.assertEqual(proposed['trial']['kind'], 'conflict')
        self.assertEqual(proposed['restore']['sets'], [['changed']])
        fixed = proposed['revision']
        self.assertEqual(len(fixed['steps']), 21)
        self.assertEqual(rereads(fixed['policy']), 22)
        self.assertEqual(fixed['policy'], original['examples'][0])
        shared = original['common']
        self.assertEqual(len(shared['steps']), 1)
        self.assertEqual(shared['steps'][0]['kind'], 'conflict')
        self.assertEqual(shared['total'], 2)
        self.assertCountEqual([rereads(p) for p in shared['examples']], [22, 27])

        # These two reports are different counterfactual handoffs of the
        # same historical data. Only the receiver's visible column changes.
        observed['visible'] = ['changed']
        alternate = choice_examples.exercise(bundle, 'copy')
        self.assertEqual(alternate['examples'], original['examples'])
        self.assertEqual([t['kind'] for t in alternate['trials']], ['conflict', 'conflict'])
        self.assertEqual(alternate['transfer'], 'lost')
        shared = alternate['common']
        self.assertEqual(len(shared['steps']), 1)
        self.assertEqual(shared['total'], 2)
        self.assertCountEqual([rereads(p) for p in shared['examples']], [1, 27])
        self.assertTrue(all(p not in original['examples'] for p in shared['examples']))
        combined = alternate['combined']
        self.assertEqual(combined['policy'], proposed['policy'])
        self.assertEqual(combined['trial']['kind'], 'accepted')
        self.assertEqual(combined['rule']['visible'], ['changed'])
        lookup = {entry['seen'][0]: entry['action'] for entry in combined['rule']['cases']}
        self.assertEqual(lookup, {True: 'reread', False: 'copy'})
        self.assertIn(combined['rule'], shared['rules'])
        for row in observed['rows']:
            pick = lookup[row['values']['changed']]
            self.assertEqual(pick, combined['policy'][row['id']])
            self.assertTrue(row['ok'][pick])

        observed['visible'] = []
        silent = choice_examples.exercise(bundle, 'copy')
        self.assertEqual(silent['trials'], alternate['trials'])
        self.assertEqual(silent['trials'][0]['rows'], ['l45_c31', 'l45_c221'])
        self.assertEqual(silent['combined']['policy'], combined['policy'])
        self.assertEqual(silent['combined']['trial']['kind'], 'conflict')
        shared = silent['common']
        self.assertEqual(shared['total'], 1)
        self.assertEqual(rereads(shared['examples'][0]), 27)

        # With a separate, hypothetical batch budget, both demonstrations
        # may fit even though their recombination fails. No such cap was measured.
        observed['visible'] = ['moved', 'changed']
        expensive = choice_examples.exercise(bundle, 'reread')
        self.assertEqual(expensive['transfer'], 'preserved')
        self.assertEqual(expensive['common']['total'], 4)
        self.assertTrue(all(rereads(p) <= 22 for p in expensive['examples']))
        self.assertEqual(rereads(expensive['combined']['policy']), 27)

    def test_only_yes_or_no_identifies_what_the_old_examples_miss(self):
        table = audit.citation_choices(json.loads(audit.WIRE.read_bytes()))['before']
        base = {r['id']: 'reread' for r in table['rows']}
        packet = dict(schema='dao-replies-v1', before=table, base=base, replies=[])
        for columns, answers, total in [
            (['moved', 'changed'], [True, True], 4),
            (['moved'], [False, True], 2),
            (['changed'], [False, False, True], 2),
            ([], [False, False, False], 1),
        ]:
            packet['replies'] = [dict(policy=base, accepted=True)]
            for i, expected in enumerate(answers):
                next_plan = replies.evaluate(packet)['next']
                selected = {key for key, action in next_plan.items() if action == 'copy'}
                self.assertEqual(len(selected), [21, 5, 26][i])
                # The recipient alone gets the projection. Send back one bit.
                rule = {}
                ok = True
                for row in table['rows']:
                    action = next_plan[row['id']]
                    reading = tuple(row['values'][col] for col in columns)
                    if not row['ok'][action] or rule.setdefault(reading, action) != action:
                        ok = False
                self.assertIs(ok, expected)
                packet['replies'].append(dict(policy=next_plan, accepted=ok))
            learned = replies.evaluate(packet)
            self.assertEqual(learned['asked'], len(answers))
            self.assertEqual(learned['worstExtra'], 3)
            self.assertEqual(learned['total'], total)
            self.assertEqual(learned['direct'], 1 + sum(answers))
            if total == 4:
                # Separate authority to copy up to 21 headers per batch would
                # give the exact same replies but refuse the untested combination.
                probe = learned['crossCheck']
                self.assertEqual(list(probe.values()).count('copy'), 26)
                for accepted in (False, True):
                    check = packet['replies'] + [dict(policy=probe, accepted=accepted)]
                    result = replies.evaluate({**packet, 'replies': check})
                    if accepted:
                        self.assertEqual(result['direct'], 4)
                        self.assertTrue(result['crossCheckPassed'])
                    else:
                        self.assertEqual(result['kind'], 'contradicted')
                        self.assertNotIn('total', result)
                        self.assertEqual(result['confirmed'], [r['policy'] for r in check[:-1]])
            else:
                self.assertIsNone(learned['crossCheck'])

    def test_only_dropping_columns_needs_two_adaptive_questions(self):
        # An extra premise from this replay. No permission changes or new groupings.
        bundle = audit.citation_choices(json.loads(audit.WIRE.read_bytes()))
        old = choice_examples.exercise(bundle, 'copy')
        five, twenty_one = old['examples']
        both = old['combined']['policy']
        receiver = bundle['current']
        found = {}
        for visible in (['moved', 'changed'], ['moved'], ['changed'], []):
            receiver['visible'] = visible

            def permits(plan):
                return choice_examples._try(plan, receiver)['kind'] == 'accepted'

            first = permits(five)
            second = permits(twenty_one if first else both)
            found[first, second] = visible
        self.assertEqual(found, {(True, True): ['moved', 'changed'], (True, False): ['moved'],
                                 (False, True): ['changed'], (False, False): []})

    def test_brake_rows_use_each_lean_result_and_preserve_unknown_order_as_an_error(self):
        rows = ['000', '010', '100', '111']
        self.assertEqual(audit.brake_claim(rows), json.loads(audit.BRAKE.read_bytes()))
        negative = audit.brake_claim([*rows[:3], '110'])
        self.assertIs(negative['bundle']['current']['rows'][3]['answer'], False)
        for invalid in [rows[1:], ['00x', *rows[1:]], list(reversed(rows))]:
            with self.assertRaises(ValueError):
                audit.brake_claim(invalid)
