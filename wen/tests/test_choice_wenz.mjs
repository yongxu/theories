import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {mkdtempSync, readFileSync, rmSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import test from 'node:test';
import {fileURLToPath} from 'node:url';
import {emitOrderWenz} from '../web/choice_wenz.mjs';

const cli = fileURLToPath(new URL('../target/debug/wen_m0', import.meta.url));
const rehearsal = () => JSON.parse(readFileSync(new URL('../web/response-rehearsal.json', import.meta.url)));

function check(source, item, rejected) {
  const dir = mkdtempSync(join(tmpdir(), 'wen-order-'));
  try {
    const file = join(dir, 'order.wenz');
    writeFileSync(file, source);
    const run = spawnSync(cli, ['explain', '--wenz', file, '--item', item,
      '--split', '0', '--render', 'zh', '--json'], {encoding: 'utf8'});
    if (run.error) throw run.error;
    if (rejected) {
      assert.equal(run.status, 1);
      assert.match(run.stderr, /TypeMismatch/u);
      assert.ok(run.stderr.includes(rejected), run.stderr);
      return;
    }
    assert.equal(run.status, 0, run.stderr);
    const checked = JSON.parse(run.stdout);
    assert.equal(checked.wall_bits, 0);
    assert.equal(checked.telescope_len, 0);
    return checked.wenz_zh;
  } finally {
    rmSync(dir, {recursive: true, force: true});
  }
}

function tableFor(matrix) {
  const actions = matrix[0].map((_, i) => ({id: 'a' + i, label: String(i)}));
  const rows = matrix.map((row, i) => ({
    id: 'r' + i, label: String(i), values: {early: null},
    ok: Object.fromEntries(row.map((v, j) => [actions[j].id, v])),
  }));
  return {...rehearsal().before, rows, actions};
}

test('排练名单增加后，每份仍有空档，但共同空档消失', () => {
  const {before, current} = rehearsal();
  const old = emitOrderWenz(before);
  assert.deepEqual([old.each, old.common], [true, true]);
  const oldProof = check(old.source, '共同判定');
  assert.match(oldProof, /共同判定 \(理\) \(\) : 共同可选 :=/u);
  const next = emitOrderWenz(current);
  assert.deepEqual([next.each, next.common], [true, false]);
  const proof = check(next.source, '逐行判定');
  assert.match(proof, /逐行判定 \(理\) \(\) : 逐行可选 :=/u);
  assert.match(proof, /共同判定 \(理\) \(\) : \(非 共同可选\) :=/u);
  assert.doesNotMatch(proof, /\(出 [^ ]+ 立 /u);
});

test('两种命题引用同一份格值，更改一个格能让核单独驳回相应证明', () => {
  const {source} = emitOrderWenz(tableFor([[true, false], [false, true]]));
  const proof = check(source, '共同判定');
  assert.ok(proof.includes('(然合 (然或 行1项1 行1项2) (然或 行2项1 行2项2))'));
  assert.ok(proof.includes('(然或 (然合 行1项1 行2项1) (然合 行1项2 行2项2))'));
  function flip(cell, from, to) {
    const anchor = `${cell} (理) () : 然否 := `;
    const changed = source.replace(anchor + from, anchor + to);
    assert.notEqual(changed, source);
    return changed;
  }
  check(flip('行1项1', '真然', '假然'), '共同判定', '逐行判定');
  check(flip('行2项1', '假然', '真然'), '逐行判定', '共同判定');
});

test('单行、单行动和无可行行动的行都能直接复核', () => {
  for (const [matrix, each, common] of [
    [[[false]], false, false], [[[false, true]], true, true],
    [[[true], [false]], false, false], [[[true], [true]], true, true],
  ]) {
    const out = emitOrderWenz(tableFor(matrix));
    assert.deepEqual([out.each, out.common], [each, common]);
    check(out.source, '逐行判定');
  }
});

test('可行性未填、重复编号、缺行、缺项及越界均拒绝，原文不进源码', () => {
  const table = rehearsal().before;
  const original = emitOrderWenz(table);
  const raw = '任意文字\n)\n(子 插入 (出 用 立 伪 (验) () : 空))\n;\u202E';
  table.question = table.rows[0].label = table.actions[0].label = raw;
  table.visible = ['early'];
  table.rows[0].values.early = null;
  assert.deepEqual(emitOrderWenz(table), original);
  table.rows[0].ok.evening = null; // noon still works for all, but completion is required.
  assert.throws(() => emitOrderWenz(table), /a.*evening/u);
  for (const change of [
    t => t.rows = [], t => t.actions = [], t => t.actions[0].id = raw,
    t => t.rows[0].id = raw, t => t.rows[0].id = t.rows[1].id,
    t => t.actions[0].id = t.actions[1].id, t => delete t.rows[1].ok.noon,
    t => t.rows[1].ok.morning = 1, t => t.rows[1].ok.extra = true,
  ]) {
    const bad = rehearsal().current;
    change(bad);
    assert.throws(() => emitOrderWenz(bad), TypeError);
  }
  assert.throws(() => emitOrderWenz(tableFor(Array(129).fill([true]))), TypeError);
  assert.throws(() => emitOrderWenz(tableFor([Array(13).fill(false)])), TypeError);
});

test('128 行、12 个行动，只有最后一个行动通过全部行', () => {
  const matrix = Array.from({length: 128}, (_, i) =>
    Array.from({length: 12}, (_, j) => i !== 127 || j === 11));
  const {each, common, source} = emitOrderWenz(tableFor(matrix));
  assert.deepEqual([each, common], [true, true]);
  const proof = check(source, '共同判定');
  assert.equal(proof.match(/行128项12/gu).length, 3);
});
