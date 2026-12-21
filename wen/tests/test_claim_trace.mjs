import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import test from 'node:test';
import {resolveClaim, projectClaim} from '../web/claim_record.mjs';
import {bindClaim, checkStatements, meaningWarning, readBack} from '../web/claim_trace.mjs';
import {renderClaim} from '../web/claim_panel.mjs';

const example = name => JSON.parse(readFileSync(new URL('../web/' + name + '.json', import.meta.url)));
const doors = (sentence = '只要「西门开」，就「能进店」。', meaning = '能进店') =>
  ({schema: 'wen-claim-v1', bundle: example('reading-doors'), sentence, meaning});
const emit = record => bindClaim(record, resolveClaim(record));

test('回到五次进店判断。核对每句的条件、结果、真假与行号', async () => {
  const reversed = doors('只要「西门开」，就「不能进店」。', '不能进店');
  const corrected = structuredClone(reversed);
  corrected.bundle.current.question = '推着婴儿车，现在不能进店吗？';
  for (const row of corrected.bundle.current.rows) row.answer = !row.answer;
  const all = [];
  for (const [record, counter] of [[doors(), ['repair']], [doors('只有「西门开」，才「能进店」。'), []],
    [doors('只要「西门开」且「坡道可用」，就「能进店」。'), []],
    [reversed, ['repair']], [corrected, ['both', 'west_only']]]) {
    const {trace, source, counterexamples} = await emit(record);
    all.push(trace.recordSha256);
    assert.equal(source.split('\n')[0], '; wen-claim-v1 sha256 ' + trace.recordSha256);
    assert.deepEqual(counterexamples, counter);
    assert.deepEqual(trace.statements.filter(s => s.refuted).map(s => s.id), counter);
    assert.deepEqual(trace.projection, projectClaim(record.bundle.current, resolveClaim(record)));
    for (const field of [trace.direction, ...trace.inputs, trace.result]) {
      assert.equal(record.sentence.slice(field.start, field.end), field.text);
    }
    for (const [i, s] of trace.statements.entries()) {
      assert.equal(s.id, trace.projection.rows[i].id);
      const lines = source.split('\n');
      assert.ok(lines[s.statementLine - 1].includes(s.item));
      assert.ok(lines[s.conditionLine - 1].includes('条件'));
      assert.ok(lines[s.resultLine - 1].includes('结果'));
    }
  }
  assert.equal(new Set(all).size, 5);
  assert.match(meaningWarning(doors(), reversed), /5 行/);
  assert.equal(meaningWarning(doors(), corrected), '');
});

test('编辑已有表时必须复核新释义。再次修改后须重新确认', {timeout: 5000}, async t => {
  const controls = new Map();
  const ready = Promise.withResolvers();
  function el(tag, style, ...children) {
    return {
      ownerDocument: document, children, value: '',
      append(...xs) {
        this.children.push(...xs);
        if (xs.some(x => x?.children?.[0]?.includes?.('--check-wenz'))) ready.resolve();
      },
      replaceChildren(...xs) { this.children = xs; },
      add(x) { this.children.push(x); },
      querySelector: () => get('form'),
      focus() {}, setAttribute() {}, showModal() {}, close() {},
    };
  }
  function get(id) {
    if (!controls.has(id)) controls.set(id, el());
    return controls.get(id);
  }
  globalThis.document = {getElementById: get, createElement: el};
  globalThis.Option = class {};
  t.after(() => { delete globalThis.document; delete globalThis.Option; });
  const {bundle, sentence, meaning} = doors();
  const accepted = [];
  renderClaim({bundle, draft: {sentence, meaning}, el, button: (text, click) => ({text, click}),
    editing() {}, apply: (_, next) => accepted.push(next.meaning)});
  await ready.promise;
  const rendered = JSON.stringify(get('claim-result').children, (key, value) => key === 'ownerDocument' ? undefined : value);
  assert.match(rendered, /条件推出结果/);
  assert.match(rendered, /原命题的否定，证明在第/);
  get('claim-tools').children[0].click();
  assert.ok(get('claim-review-meaning').hidden);
  get('claim-input').value = '只要「西门开」，就「不能进店」。';
  get('claim-input').oninput();
  get('claim-outcome').value = '不能进店';
  get('claim-outcome').oninput();
  assert.equal(get('claim-review-meaning').hidden, false);
  assert.match(get('claim-preview').textContent, /5 行/);
  const submit = () => get('form').onsubmit({preventDefault() {}});
  submit();
  assert.match(get('claim-error').textContent, /先确认/);
  get('claim-reviewed').checked = true;
  get('claim-input').oninput();
  submit();
  assert.deepEqual(accepted, []);
  get('claim-reviewed').checked = true;
  submit();
  assert.deepEqual(accepted, ['不能进店']);
});

test('不靠主读法选列。即使整列同答，错配列号、方向、结果或次序也应拒绝', async () => {
  const record = doors('「能进店」 当且仅当 「坡道可用」 且 「西门开」');
  const table = record.bundle.current;
  for (const row of table.rows) row.values.east = row.values.west;
  const rule = resolveClaim(record);
  for (const change of [{mode: 'if'}, {columns: ['ramp','east']}, {columns: ['west','ramp']}, {action:'west'}]) {
    assert.throws(() => readBack(record, {...rule, ...change}), /复读/);
  }
  const {source, trace} = await emit(record);
  for (const mutated of [
    source.replace('(然合 真然 假然)', '(然合 假然 真然)'),
    source.replace('(箭 行1条件 行1结果)', '(箭 行1结果 行1条件)'),
    source.replace('行1结果 (理) () : 理境 := (然真 假然)', '行1结果 (理) () : 理境 := (然真 真然)'),
    source.replace('行5判定', '行4判定'),
    source.replace('行1判定 (理) () : (合', '行1判定 (理) () : (非 (合'),
  ]) assert.throws(() => checkStatements(mutated, trace.projection), /复读/);
});

test('行动、引号内的连接词、补充平面字符和逗号两种写法', async () => {
  for (const sentence of [' 只有 「甲🚌且乙」, 才 能选 「中午」。', '能选「中午」当且仅当「甲🚌且乙」',
    '只要「甲🚌且乙」，就「中午」']) {
    const record = {schema: 'wen-claim-v1', bundle: example('response-rehearsal'), sentence, meaning: 'noon'};
    record.bundle.current.columns.find(c => c.id === 'early').label = '甲🚌且乙';
    const {source, trace} = await emit(record);
    assert.equal(trace.result.action, 'noon');
    assert.equal(trace.inputs[0].id, 'early');
    assert.equal(sentence.slice(trace.result.start, trace.result.end), '中午');
    assert.ok(!source.includes('甲🚌且乙'));
    assert.throws(() => readBack(record, {...resolveClaim(record), action: 'morning'}), /结果/);
  }
});

test('原稿配对独立于对象键次序，语境、未用列和原文不混入数学正文', async () => {
  const record = doors();
  const {source} = await emit(record);
  const flipped = JSON.parse(JSON.stringify(record, (_, v) =>
    !v || typeof v !== 'object' || Array.isArray(v) ? v : Object.fromEntries(Object.entries(v).reverse())));
  assert.equal((await emit(flipped)).source, source);
  for (const change of [r => r.sentence += ' ', r => r.bundle.current.scope = '另一天\n(子 偷加)',
    r => r.bundle.current.observer = '别人', r => r.bundle.current.rows[0].values.east = true]) {
    const next = structuredClone(record);
    change(next);
    const edited = (await emit(next)).source;
    assert.notEqual(edited, source);
    assert.equal(edited.slice(edited.indexOf('\n')), source.slice(source.indexOf('\n')));
  }
});
