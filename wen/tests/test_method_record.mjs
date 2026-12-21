import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import test from 'node:test';
import {recordOf, sampleClaim} from '../web/claim_draft.mjs';
import {serializeClaim} from '../web/claim_record.mjs';
import {libraryClaim} from '../web/inquiry_plan.mjs';
import {makeMethod, parseMethod, serializeMethod} from '../web/method_record.mjs';
import {maxBytes} from '../web/reading.mjs';

const name = '先问书在哪一馆';
const ask = column => ({column, yes: {answer: true}, no: {answer: false}});
const root = method => method.program.groups[0].root;

test('取名保留两版原表，问法只带读数、问题和答案，原材料后改不影响副本', () => {
  const source = libraryClaim();
  const method = makeMethod(name, source);
  assert.deepEqual(method, {
    schema: 'wen-method-v1', name, source, permitted: ['east', 'eastopen', 'westopen'],
    terms: source.bundle.current.columns,
    program: {visible: [], groups: [{seen: [], root: {
      column: 'east', yes: ask('eastopen'), no: ask('westopen'),
    }}]},
  });
  const text = serializeMethod(method);
  assert.deepEqual(JSON.parse(text).source, JSON.parse(serializeClaim(source)));
  source.bundle.before.rows.length = 0;
  source.bundle.current.rows[0].values.east = false;
  assert.equal(serializeMethod(method), text);
  assert.deepEqual(parseMethod(text), method);
  assert.equal(serializeMethod(parseMethod(text)), text);
});

test('原句没提馆别，仍能拦住追问列从“书留在东馆”单边改为“书留在西馆”', () => {
  const method = makeMethod(name, libraryClaim());
  const text = serializeMethod(method);
  for (const copy of [method, parseMethod(text)]) {
    copy.source.bundle.current.columns[0].label = '书留在西馆';
    assert.deepEqual(copy.terms[0], {id: 'east', label: '书留在东馆'});
    assert.throws(() => serializeMethod(copy), /列名/);
  }
  const wire = JSON.parse(text);
  wire.source.bundle.current.columns[0].label = '书留在西馆';
  assert.throws(() => parseMethod(JSON.stringify(wire)), /列名/);
  root(wire).yes.yes.answer = false;
  assert.throws(() => parseMethod(JSON.stringify(wire)), /推荐问法/);
});

test('选列次序和未填项照存，执行只用填全的可见列和选中列，分组顺序稳定', () => {
  const source = libraryClaim(), table = source.bundle.current;
  table.visible = ['day', 'east'];
  for (const id of ['day', 'call']) {
    table.columns.push({id, label: id});
    for (const row of table.rows) row.values[id] = null;
  }
  const permitted = ['westopen', 'call', 'eastopen'];
  const method = makeMethod(name, source, permitted);
  permitted.pop();
  assert.deepEqual(method.permitted, ['westopen', 'call', 'eastopen']);
  assert.deepEqual(method.terms, table.columns);
  assert.deepEqual(method.program, {visible: ['east'], groups: [
    {seen: [true], root: ask('eastopen')}, {seen: [false], root: ask('westopen')},
  ]});
  assert.deepEqual(parseMethod(serializeMethod(method)), method);
  assert.deepEqual(makeMethod(name, source).permitted, ['eastopen', 'westopen', 'call']);
  for (const edit of [
    p => p.visible.unshift('day'), p => p.groups.reverse(), p => p.groups.pop(),
    p => p.groups[0].seen[0] = 1, p => p.groups[1].root.column = 'call',
  ]) {
    const wire = JSON.parse(serializeMethod(method));
    edit(wire.program);
    assert.throws(() => parseMethod(JSON.stringify(wire)), /不一致/);
  }
});

test('不用追问也能取名，不可判和待补全分开拒绝，行动表不适用', () => {
  const source = libraryClaim();
  assert.throws(() => makeMethod(name, source, []), /分不清/);
  const table = source.bundle.current;
  table.visible = ['east'];
  for (const ids of [null, 'eastopen', ['missing'], ['east'], ['westopen', 'westopen']]) {
    assert.throws(() => makeMethod(name, source, ids), TypeError);
  }
  table.rows[0].answer = null;
  assert.throws(() => makeMethod(name, source), /补全/);
  table.rows = [table.rows[1]];
  table.visible = [];
  const method = makeMethod(name, source, []);
  assert.deepEqual(parseMethod(serializeMethod(method)).program, {
    visible: [], groups: [{seen: [], root: {answer: true}}],
  });
  const bundle = JSON.parse(readFileSync(new URL('../web/response-rehearsal.json', import.meta.url), 'utf8'));
  assert.throws(() => makeMethod(name, recordOf(bundle, sampleClaim('rehearsal'))), /真假表/);
});

test('导出与重开都拒绝错版、漏项、越权列、深层多字段和伪造答案', () => {
  const method = makeMethod(name, libraryClaim());
  const text = serializeMethod(method);
  for (const edit of [
    m => m.schema = 'wen-method-v2', m => delete m.permitted, m => delete m.program,
    m => delete m.terms, m => m.terms.reverse(), m => m.terms[0].label = '书留在西馆',
    m => m.terms[1].id = 'other', m => m.terms[2].answer = true,
    m => m.name = ' ', m => m.verdict = true, m => m.permitted.pop(),
    m => m.program.visible.push('east'), m => m.program.groups[0].rows = ['r1'],
    m => root(m).no.column = 'r6', m => delete root(m).yes.no,
    m => root(m).no.yes.answer = false, m => root(m).yes.no.answer = 0,
    m => root(m).yes.no.label = '两馆都关', m => root(m).no.no.rows = ['r8'],
    m => m.source.bundle.current.rows.forEach(row => row.answer = !row.answer),
  ]) {
    const copy = structuredClone(method), wire = JSON.parse(text);
    edit(copy);
    edit(wire);
    assert.throws(() => serializeMethod(copy), TypeError);
    assert.throws(() => parseMethod(JSON.stringify(wire)), TypeError);
  }
  root(method).yes.no.tag = undefined;
  assert.throws(() => serializeMethod(method), /不一致/);
});

test('即便另一问法每行都答对，也不能借同值列冒充原表推荐的那棵树', () => {
  const source = libraryClaim(), table = source.bundle.current;
  table.columns.push({id: 'copy', label: '东馆留书的另一条记录'});
  for (const row of table.rows) row.values.copy = row.values.east;
  for (const permitted of [undefined, ['east', 'eastopen', 'westopen']]) {
    const wire = JSON.parse(serializeMethod(makeMethod(name, source, permitted)));
    assert.equal(root(wire).column, 'east');
    root(wire).column = 'copy';
    assert.throws(() => parseMethod(JSON.stringify(wire)), /不一致/);
  }
});

test('名称、原句绑定和重复 JSON 字段各自核对，数组有序而对象键可换序', () => {
  const source = libraryClaim();
  for (const bad of ['', null, '  ', '甲\n乙', '\uD800', '字'.repeat(501)]) {
    assert.throws(() => makeMethod(bad, source), /取名/);
  }
  const method = makeMethod('📚'.repeat(500), source);
  const text = serializeMethod(method);
  const wire = JSON.parse(text);
  const {column, yes, no} = root(wire);
  wire.program.groups[0].root = {no, column, yes};
  assert.deepEqual(parseMethod(JSON.stringify(wire)), method);
  wire.source.binding.question = '换问';
  assert.throws(() => parseMethod(JSON.stringify(wire)), /问句/);
  delete wire.source.binding;
  assert.throws(() => parseMethod(JSON.stringify(wire)), /缺少/);
  assert.throws(() => parseMethod(text.replace('"answer":true', '"answer":false,"answer":true')), /重复/);
});

test('1 MiB 限制连同绑定和问法一起计算，原句能导出不保证整份放得下', () => {
  const method = makeMethod(name, libraryClaim());
  method.source.sentence += ' '.repeat(maxBytes - Buffer.byteLength(serializeMethod(method)));
  const text = serializeMethod(method);
  assert.equal(Buffer.byteLength(text), maxBytes);
  assert.throws(() => parseMethod(text + ' '), /1 MiB/);
  method.source.sentence += ' ';
  assert.ok(Buffer.byteLength(serializeClaim(method.source)) < maxBytes);
  assert.throws(() => serializeMethod(method), /1 MiB/);
  assert.throws(() => makeMethod(name, method.source), /1 MiB/);
});
