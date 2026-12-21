import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {mkdtempSync, readFileSync, rmSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import test from 'node:test';
import {fileURLToPath} from 'node:url';
import {begin, change, handoff, receive, review} from '../web/revision_session.mjs';
import {reviewWenz} from '../web/review_wenz.mjs';
import {examplePair} from '../web/use_examples.mjs';

const cli = process.env.WEN_M0 || fileURLToPath(new URL('../target/debug/wen_m0', import.meta.url));
const pickup = readFileSync(new URL('../web/reading-pickup.json', import.meta.url), 'utf8');
const {evidenceText} = examplePair('pickup', pickup);

function check(source, rejected) {
  const dir = mkdtempSync(join(tmpdir(), 'review-wenz-'));
  try {
    const file = join(dir, 'review.wenz');
    writeFileSync(file, source);
    const run = spawnSync(cli, ['explain', '--wenz', file, '--item', '当下判定',
      '--split', '0', '--render', 'zh', '--json'], {encoding: 'utf8'});
    if (run.error) throw run.error;
    if (rejected) {
      assert.equal(run.status, 1);
      assert.match(run.stderr, /TypeMismatch/u);
      assert.ok(run.stderr.includes(rejected), run.stderr);
      return;
    }
    assert.equal(run.status, 0, run.stderr);
    const result = JSON.parse(run.stdout);
    assert.equal(result.wall_bits, 0);
    assert.equal(result.telescope_len, 0);
    return result.wenz_zh;
  } finally {
    rmSync(dir, {recursive: true, force: true});
  }
}

function voted(quorum = 2) {
  let round = begin(evidenceText, '怀疑', '复查取件条件。', quorum);
  for (const actor of ['甲', '乙']) round = change(round, {type: 'endorse', actor});
  return round;
}

function sourceFor(round) {
  const {consent, current} = review(receive(handoff([round])).history[0]);
  return reviewWenz(consent, current.report.kind === 'holds');
}

// Compare the checked statements with the result of performing each
// release on a fresh copy of the same round.
function compare(round, expected) {
  const checked = check(sourceFor(round));
  const statements = [...checked.matchAll(/^\(出 律 藏 (当下|仅解[甲乙丙])判定 \(理\) \(\) : (.+) :=/gmu)];
  const decisions = Object.fromEntries(statements.map(([, name, type]) => [name, !type.startsWith('(非 ')]));
  assert.deepEqual(decisions, expected);
  const {ready, consent} = review(round);
  assert.equal(decisions.当下, ready);
  for (const actor of consent.paused) {
    const after = change(round, {type: 'resume', actor});
    assert.equal(decisions['仅解' + actor], review(after).ready);
  }
  return checked;
}

test('同票、同为暂缓，仅解丙时另一席仍能拦住清单', () => {
  const once = change(voted(), {type: 'pause', actor: '丙'});
  const twice = change(once, {type: 'pause', actor: '乙'});
  compare(once, {当下: false, 仅解丙: true});
  const proof = compare(twice, {当下: false, 仅解乙: false, 仅解丙: false});
  assert.match(proof, /仅解丙有暂缓 .*:=\s*\(然或 甲暂缓 \(然或 乙暂缓 假然\)\)/u);
  assert.match(proof, /仅解乙有暂缓 .*:=\s*\(然或 甲暂缓 \(然或 假然 丙暂缓\)\)/u);
});

test('解除自己的暂缓不撤同意，票数不够时解除最后一席也不获许可', () => {
  const single = change(voted(1), {type: 'withdraw', actor: '乙'});
  const enough = change(single, {type: 'pause', actor: '甲'});
  compare(enough, {当下: false, 仅解甲: true});
  const short = change(voted(3), {type: 'pause', actor: '甲'});
  const proof = compare(short, {当下: false, 仅解甲: false});
  compare(change(short, {type: 'endorse', actor: '丙'}), {当下: false, 仅解甲: true});
  assert.match(proof, /足票判定 .*: \(非 \(然真 足票\)\)/u);
  assert.match(proof, /仅解甲暂缓判定 .*: \(非 \(然真 仅解甲有暂缓\)\)/u);
});

test('已生成和现表不支持分别阻止许可，输入的 ready 不进证明', () => {
  const pair = voted();
  compare(pair, {当下: true});
  compare(change(pair, {type: 'execute'}), {当下: false});
  const {consent} = review(pair);
  assert.equal(reviewWenz({...consent, ready: false}, true), sourceFor(pair));
  const unsupported = check(reviewWenz(consent, false));
  assert.match(unsupported, /当下判定 .*: \(非 \(规则许可 当下有暂缓\)\)/u);
});

test('只改一项输入，保留旧证明，核能驳回相应判定', () => {
  const source = sourceFor(change(voted(), {type: 'pause', actor: '丙'}));
  function alter(before, after, rejected) {
    const changed = source.replace(before, after);
    assert.notEqual(changed, source);
    check(changed, rejected);
  }
  function flip(name, value, rejected) {
    const prefix = name + ' (理) () : 然否 := ';
    alter(prefix + value, prefix + (value === '真然' ? '假然' : '真然'), rejected);
  }
  flip('乙同意', '真然', '足票判定');
  alter('(数继 (数继 数零))', '(数继 (数继 (数继 数零)))', '足票判定');
  flip('乙暂缓', '假然', '仅解丙暂缓判定');
  flip('现表支持', '真然', '仅解丙判定');
  flip('已生成', '假然', '仅解丙判定');
});

test('重复席位、越界门槛、缺项和非布尔支持不进入源码', () => {
  const {consent} = review(voted());
  for (const bad of [{active: ['甲', '甲']}, {paused: ['丁']}, {paused: Array(1)},
    {quorum: 0}, {quorum: 4}, {quorum: '2'}, {executed: undefined}, {active: null}]) {
    assert.throws(() => reviewWenz({...consent, ...bad}, true), TypeError);
  }
  assert.throws(() => reviewWenz(consent, '否'), TypeError);
});
