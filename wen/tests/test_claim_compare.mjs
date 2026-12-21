import {readFileSync} from 'node:fs';
import assert from 'node:assert/strict';
import test from 'node:test';
import {compareDrafts} from '../web/claim_compare.mjs';
import {sampleClaim, reviseClaim} from '../web/claim_draft.mjs';
import {parseBundle} from '../web/reading.mjs';

const pickup = () => parseBundle(readFileSync(new URL('../web/reading-pickup.json', import.meta.url), 'utf8'));
const a = sampleClaim('pickup');
const b = reviseClaim(a, 'if', ['已到站']);

test('从原表追问到现表反驳，不把新材料或假设带回原表', () => {
  const pair = pickup();
  const old = compareDrafts(pair, a, b, true);
  assert.deepEqual(old.kinds, ['holds', 'holds']);
  assert.equal(old.match, undefined);
  assert.equal(old.difference.kind, 'question');
  assert.deepEqual(old.difference.values, {here: false, valid: true});
  assert.deepEqual(old.difference.no, [false, true]);
  const now = compareDrafts(pair, a, b);
  assert.deepEqual(now.kinds, ['refuted', 'refuted']);
  assert.deepEqual(now.difference, {kind: 'observed', id: 'early', left: false, right: true});
  assert.deepEqual(pair, pickup());
});

test('已列组合先回到原行，区分待核和已有答案', () => {
  const pair = pickup();
  for (const answer of [false, null]) {
    pair.current.rows.find(row => row.id === 'early').answer = answer;
    const report = compareDrafts(pair, reviseClaim(a, 'onlyIf'), reviseClaim(b, 'onlyIf'));
    assert.deepEqual(report.match, {id: 'early', answer});
    assert.equal(report.difference.kind, 'question');
  }
});

test('只在乙句用到的列也须在原表保持原义和编号', () => {
  for (const term of ['question', 'scope', 'observer', 'id', 'label']) {
    const pair = pickup();
    const t = pair.before;
    if (term === 'label') t.columns[0].label = '已入柜';
    else if (term === 'id') {
      t.columns[0].id = 'other';
      for (const r of t.rows) {
        r.values.other = r.values.here;
        delete r.values.here;
      }
    } else t[term] += '（另一处）';
    assert.throws(() => compareDrafts(pair, a, b, true), /不一致/);
    assert.equal(compareDrafts(pair, a, b).difference.id, 'early');
  }
  assert.throws(() => compareDrafts(pickup(), a, {...b, stale: true}), /核对/);
  assert.throws(() => compareDrafts(pickup(), a, {...b, meaning: '今天能取件'}), /同一件/);
});
