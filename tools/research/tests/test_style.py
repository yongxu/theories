"""Readability lint: form only, never the substance of a boundary, and never how long a text is (row NW)."""
import copy
import json
import unittest

from tools.research import registry, research, style


def v1_record(**fields):
    base = {'id': 'example', 'schema_version': 1, 'title': {'en': 'Example', 'zh': '例'},
            'claim': {'en': 'Every step keeps the balance.', 'zh': '每一步保持平衡。'},
            'limitations': {'en': 'Stated for discrete steps.', 'zh': '按离散步骤陈述。'},
            'validation_scope': {'en': 'Checked.', 'zh': '已查。'}, 'correspondence': {'en': 'Formal.', 'zh': '形式。'},
            'next_delta': {'en': 'None.', 'zh': '无。'}, 'hypotheses': [], 'counterexamples': []}
    base.update(fields)
    return base


def v2_record(**fields):
    r = v1_record(schema_version=2, statement={'en': 'Every step keeps the balance.', 'zh': '每一步保持平衡。'})
    r.pop('limitations')
    r.update(fields)
    return r


class LintTests(unittest.TestCase):
    def rules(self, record):
        return {f['rule'] for f in style.lint(record)}

    def test_process_markers_in_claim(self):
        r = v1_record(claim={'en': 'P92 shows the bound (receipt 20261013T125626.097616Z); this round adds §29.', 'zh': '本轮'})
        found = self.rules(r)
        for rule in ('process-marker:round-number', 'process-marker:receipt-timestamp', 'process-marker:round-narration', 'process-marker:section-reference'):
            self.assertIn(rule, found)

    def test_lean_names_and_letters_are_not_round_numbers(self):
        r = v1_record(claim={'en': 'Uses World.P2 and P(x), J1–J4, BC1 and G0.', 'zh': '使用 G0。'})
        self.assertNotIn('process-marker:round-number', self.rules(r))

    def test_process_markers_outside_public_fields_are_allowed_singly(self):
        r = v2_record(validation_scope={'en': 'The P92 receipt binds the module.', 'zh': 'P92 回执绑定该模块。'})
        self.assertEqual([f for f in style.lint(r) if f['rule'].startswith('process-marker')], [])

    def test_stock_boundary_is_suggested_as_key(self):
        r = v1_record(limitations={'en': 'Stated for discrete steps; evaluates neither arising nor ceasing.', 'zh': '…'},
                      claim={'en': 'Each run returns. No ethical premise and no Lean axiom is used.', 'zh': '每次运行都返回。不用伦理前提，也不用 Lean 公理。'})
        keys = {f['detail'] for f in style.lint(r) if f['rule'] == 'stock-boundary'}
        for key in ('discrete-steps', 'no-evaluation', 'no-ethical-premise'):
            self.assertTrue(any(key in k for k in keys), key)

    def test_suggested_keys_exist_in_the_shared_file(self):
        self.assertLessEqual(set(style.STOCK), set(registry.standard_boundaries()))

    def test_v1_findings_are_warnings_only(self):
        r = v1_record(claim={'en': 'P92 ' * 600, 'zh': 'x'}, title={'en': 'A title: ' + 'that carries the whole statement ' * 5, 'zh': '题'})
        self.assertTrue(style.lint(r))
        self.assertEqual({f['severity'] for f in style.lint(r)}, {'warning'})

    def test_v1_statement_is_checked_like_schema_2(self):
        r = v1_record(statement={'en': 'P92 shows it. ' + 'x' * 300, 'zh': '陈述'})
        errors = {(f['field'], f['rule']) for f in style.lint(r) if f['severity'] == 'error'}
        self.assertEqual(errors, {('statement', 'process-marker:round-number')})

    def test_v2_hard_rules_are_errors_and_length_is_no_rule(self):
        r = v2_record(statement={'en': 'Target: P90 shows it.', 'zh': '目标'}, claim={'en': 'x' * 1600, 'zh': '式'},
                      title={'en': 'T' * 101, 'zh': '题'})
        by_rule = {(f['field'], f['rule']): f['severity'] for f in style.lint(r)}
        self.assertEqual(by_rule, {('statement', 'process-marker:round-number'): 'error'})

    def test_overview_is_always_a_warning(self):
        overview = {'title': {'en': 'P92 result', 'zh': '结果'}, 'summary': {'en': 'Summary.', 'zh': '摘要。'}, 'evidence': {'en': 'Receipt.', 'zh': '回执。'}}
        for r in (v1_record(overview=overview), v2_record(overview=overview)):
            found = [f for f in style.lint(r) if f['field'].startswith('overview.')]
            self.assertTrue(found)
            self.assertEqual({f['severity'] for f in found}, {'warning'})

    def test_round_accretion(self):
        r = v1_record(validation_scope={'en': 'P90 ok. P92 ok. P94 ok. P97 ok.', 'zh': '…'})
        self.assertIn('round-accretion', self.rules(r))
        self.assertIn('error', {f['severity'] for f in style.lint(v2_record(validation_scope=r['validation_scope'])) if f['rule'] == 'round-accretion'})

    def test_statement_leads_with_what_the_result_does(self):
        self.assertIn('negation-lead', self.rules(v2_record(statement={'en': 'No run returns.', 'zh': '无运行返回。'})))
        # a statement of which differences make a difference is the theorem's own relation, not a negation to lead away from
        self.assertNotIn('negation-lead', self.rules(v2_record(
            statement={'en': 'A fall of the level makes no difference to the way while the level meets the need.', 'zh': '水平满足所需时，其下降于其道无别。'})))
        self.assertNotIn('negation-lead', self.rules(v2_record(statement={'en': 'A run returns exactly when it is lossless.', 'zh': '运行恰在无损时返回。'})))

    def test_items_of_several_sentences_give_no_finding(self):
        # The two-sentence rule was removed at Ren's word (row NW, second round).
        item = {'en': 'It holds at one model. It holds at the next. It does not reach a third. Nor a fourth.',
                'zh': '在一个模型上成立。在下一个上成立。不及第三个。也不及第四个。', 'kind': 'scope'}
        r = v2_record(does_not_show=[item] * 9, not_required=[item] * 3)
        self.assertEqual([f for f in style.lint(r) if f['field'].startswith(('does_not_show', 'not_required'))], [])


class NoLengthLimitTests(unittest.TestCase):
    """Ren, 30 November 2026: no hard limit on how many words a thing needs (row NW). Long fields, long items and many
    items give no finding; the checks of form still fire."""

    def long_record(self, **fields):
        sentence = 'Each step keeps the balance along the run, read at every scale the theorem names'
        law = {'en': (sentence + ', ') * 12 + 'and at the last.', 'zh': '每一步沿运行保持平衡，' * 40 + '直至最后。', 'declarations': ['A.b']}
        limit = {'en': sentence + ' and ' + sentence.lower() + '.', 'zh': '每一步保持平衡。' * 40, 'kind': 'scope'}
        r = v2_record(title={'en': 'A long title naming ' + 'the balance of each step ' * 8, 'zh': '每一步的平衡' * 20},
                      statement={'en': (sentence + '; ') * 10 + 'and so on.', 'zh': '每一步沿运行保持平衡；' * 40},
                      claim={'en': (sentence + '. ') * 40, 'zh': '每一步保持平衡。' * 200},
                      validation_scope={'en': 'Checked in Lean, ' * 80, 'zh': '已查。' * 200},
                      correspondence={'en': 'Formal. ' * 300, 'zh': '形式。' * 300},
                      next_delta={'en': 'Prove the next law. ' * 40, 'zh': '证明下一条律。' * 60},
                      laws=[law] * 45, hypotheses=[law] * 12, does_not_show=[limit] * 12,
                      not_required=[limit] * 9, progress=[limit] * 20)
        r.update(fields)
        return r

    def test_long_fields_and_many_items_give_no_finding(self):
        r = self.long_record()
        self.assertGreater(len(r['statement']['en']), 300)
        self.assertGreater(len(r['laws'][0]['en']), 420)
        self.assertGreater(len(r['does_not_show']), 8)
        self.assertGreater(len(r['title']['en']), 100)
        self.assertEqual(style.lint(r), [])

    def test_long_schema_1_record_gives_no_finding(self):
        r = v1_record(title={'en': 'T' * 200, 'zh': '题' * 100}, claim={'en': 'Every step keeps the balance. ' * 100, 'zh': '式' * 900},
                      limitations={'en': 'Only at a represented model. ' * 60, 'zh': '仅在所表示的模型。' * 60},
                      statement={'en': 'Every step keeps the balance, ' * 30 + 'always.', 'zh': '陈述' * 100})
        self.assertEqual(style.lint(r), [])

    def test_form_checks_still_fire_on_a_long_record(self):
        r = self.long_record(statement={'en': 'No run returns; ' + 'P92 shows it. ' + 'x' * 400, 'zh': '本轮'},
                             validation_scope={'en': 'P90 ok. P92 ok. P94 ok. ' + 'Checked. ' * 100, 'zh': '…'},
                             claim={'en': 'Stated for discrete steps. ' * 30, 'zh': '式'},
                             does_not_show=[{'en': 'One. Two. Three.', 'zh': '一。', 'kind': 'scope'}] * 10)
        by_rule = {(f['field'].split('[')[0], f['rule']): f['severity'] for f in style.lint(r)}
        self.assertEqual(by_rule[('statement', 'process-marker:round-number')], 'error')
        self.assertEqual(by_rule[('statement', 'process-marker:round-narration')], 'error')
        self.assertEqual(by_rule[('statement', 'negation-lead')], 'warning')
        self.assertEqual(by_rule[('validation_scope', 'round-accretion')], 'error')
        self.assertEqual(by_rule[('claim', 'stock-boundary')], 'warning')
        self.assertFalse({rule for _, rule in by_rule} & {'length', 'item-count', 'v1-growth', 'one-sentence'})

    def test_no_cap_constants_remain(self):
        for name in ('STATEMENT_CAP', 'CAPS_V1', 'CAPS_V2', 'HARD_CAPS', 'ITEM_CAPS_V2', 'GROWTH_FIELDS', 'GROWTH_TOLERANCE'):
            self.assertFalse(hasattr(style, name), name)


class RatchetTests(unittest.TestCase):
    def test_growth_of_text_is_never_a_finding(self):
        # The growth ratchet on schema-1 boundaries was lifted with the length caps (row NW).
        old = v1_record()
        new = copy.deepcopy(old)
        new['limitations']['en'] += ' A further boundary sentence, as long as the result needs it to be. ' * 5
        new['correspondence']['zh'] += '另加一句。' * 20
        self.assertEqual(style.downgrade(old, new), [])
        self.assertFalse(hasattr(style, 'growth'))

    def test_schema_2_may_not_return_to_schema_1(self):
        self.assertEqual([f['rule'] for f in style.downgrade(v2_record(), v1_record())], ['schema-downgrade'])
        self.assertEqual(style.downgrade(v1_record(), v2_record()), [])

    def test_changed_record_is_compared_with_its_committed_bytes(self):
        records, _ = registry.load_records()
        path = str(registry.record_path(records[0]).relative_to(registry.ROOT))
        committed = json.loads(research.subprocess.check_output(['git', 'show', f'HEAD:{path}'], cwd=registry.ROOT))
        record = dict(copy.deepcopy(committed), _record_path=path)
        self.assertEqual(research.ratchet([record], 'HEAD', {path}), [])
        # Longer text is no finding.
        record['validation_scope'] = {k: v + ' Another receipt paragraph, appended with its receipt.' * 10 for k, v in committed['validation_scope'].items()}
        self.assertEqual(research.ratchet([record], 'HEAD', {path}), [])
        if committed.get('schema_version') == 2:
            record['schema_version'] = 1
            found = research.ratchet([record], 'HEAD', {path})
            self.assertEqual({(f['field'], f['rule'], f['severity']) for f in found}, {('schema_version', 'schema-downgrade', 'error')})

    def test_new_schema_1_record_is_a_warning(self):
        record = dict(v1_record(id='not-yet-committed-example'), _record_path='theories/becoming/results/records/not-yet-committed-example.json')
        found = research.ratchet([record], 'HEAD', {record['_record_path']})
        self.assertEqual([(f['rule'], f['severity']) for f in found], [('new-v1-record', 'warning')])


class MarketWordTests(unittest.TestCase):
    """Words of exchange: warned in schema-2 public fields and in spine declaration names."""

    def found(self, record):
        return [(f['field'], f['severity']) for f in style.lint(record) if f['rule'] == 'market-word']

    def test_schema_2_public_fields_warn_in_both_languages(self):
        r = v2_record(statement={'en': 'The reading credits each event at its cost.', 'zh': '读法以其代价记入每个事件。'})
        self.assertEqual(self.found(r), [('statement', 'warning'), ('statement', 'warning')])

    def test_schema_1_evidence_and_scientific_terms_are_not_warned(self):
        self.assertEqual(self.found(v1_record(claim={'en': 'The reading credits each event.', 'zh': '记入。'})), [])
        self.assertEqual(self.found(v2_record(validation_scope={'en': 'Paid receipts.', 'zh': '回执。'})), [])
        r = v2_record(statement={'en': "The counting form of Price's equation; credit assignment; the full account.",
                                 'zh': '生成本身承担要求；形成本身；完成本目标。'})
        self.assertEqual(self.found(r), [])

    def test_checker_uses_the_same_words(self):
        checker = load_checker()
        for word in checker.MARKET_WORDS:
            self.assertTrue(style.MARKET_EN.fullmatch(word), word)
        for word in ('cost', 'charged', 'budget', 'paid', 'pricing', 'spent', 'credited', 'fees', 'profit', 'funding'):
            self.assertIn(word, checker.MARKET_WORDS)

    def test_checker_reports_spine_names_outside_the_allowed_terms(self):
        checker = load_checker()
        registry_ = {'Becoming.Ranking': [{'name': 'Becoming.Ranking.stops_credited', 'kind': 'theorem'},
                                          {'name': 'Becoming.Ranking.pairDraw', 'kind': 'def'}],
                     'Becoming.Evolution': [{'name': 'Becoming.price', 'kind': 'theorem'}],
                     'Elsewhere': [{'name': 'Elsewhere.costOf', 'kind': 'def'}]}
        self.assertEqual(checker.market_names(registry_), {'Becoming.Ranking.stops_credited': ['credited']})
        self.assertEqual(checker.name_words('Becoming.LPOOf_x'), ['becoming', 'lpo', 'of', 'x'])


def load_checker():
    import importlib.util
    path = registry.ROOT / 'experiments/integrated-correction/general-framework/generative-basis/lean/becoming/check_becoming.py'
    spec = importlib.util.spec_from_file_location('check_becoming_for_tests', path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


if __name__ == '__main__':
    unittest.main()
