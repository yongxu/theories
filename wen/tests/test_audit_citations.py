"""A current line number and a short name can both point to the wrong thing."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from mirror import choice, response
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

    def test_brake_rows_use_each_lean_result_and_preserve_unknown_order_as_an_error(self):
        rows = ['000', '010', '100', '111']
        self.assertEqual(audit.brake_claim(rows), json.loads(audit.BRAKE.read_bytes()))
        negative = audit.brake_claim([*rows[:3], '110'])
        self.assertIs(negative['bundle']['current']['rows'][3]['answer'], False)
        for invalid in [rows[1:], ['00x', *rows[1:]], list(reversed(rows))]:
            with self.assertRaises(ValueError):
                audit.brake_claim(invalid)
