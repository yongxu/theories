import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {mkdtempSync, rmSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import test from 'node:test';
import {comparePair,contextSource,sources,study} from '../web/word_study.mjs';
import {interpret,usageSource} from '../web/word_sentence.mjs';
import {wordChecks, wordWenz} from '../web/word_wenz.mjs';

// States 1 and 3 are different histories ending in east. Appending east
// can reach either one, but reading the last item never distinguishes them.
const machine = {step: [[1, 2], [3, 2], [1, 2], [1, 2]], read: [[0], [1], [2], [1]]};
const learned = {classes: [[0], [1, 3], [2]], of: [0, 1, 2, 1]};

test('正文只给三种词态及用法，另稿核对全部四条原记录', () => {
  const source = wordWenz(machine, learned);
  assert.deepEqual([...source.matchAll(/\(构 (词\d+) /gu)].map(m => m[1]), ['词0', '词1', '词2']);
  assert.match(source, /起点 \(理\) \(\) : 词态 := 词0/u);
  assert.match(source, /追加东 .* : 词态 :=/u);
  assert.match(source, /读末 .* : 读值 :=/u);
  assert.doesNotMatch(source, /出 律|出 \S+ 立|读首|只填东|撤掉末项/u);
  const checks = wordChecks(machine, learned);
  assert.equal(checks.match(/出 律 藏 核/gu).length, 1 + 4 * 3);
  assert.match(checks, /核3追加东 .* \(追加东 词1\) 词1\)/u);
  assert.match(checks, /核3读末 .* \(读末 词1\) 东\)/u);
  assert.match(checks, /核0读末 .* \(读末 词0\) 空项\)/u);
});

test('起点跟随原状态零的归类，动作和读数依表的次序给出', () => {
  const full = {step: [[1, 1, 1, 1, 0, 0], [1, 1, 1, 1, 0, 0]], read: [[0, 0], [1, 2]]};
  const ids = {classes: [[1], [0]], of: [1, 0]};
  const source = wordWenz(full, ids);
  assert.deepEqual([...source.matchAll(/出 用 透 (\S+) /gu)].map(m => m[1]),
    ['起点', '追加东', '追加西', '只填东', '只填西', '清空', '撤掉末项', '读末', '读首', '填东', '填西']);
  assert.match(source, /起点 \(理\) \(\) : 词态 := 词1/u);
  const checks = wordChecks(full, ids);
  assert.match(checks, /核1撤掉末项 .* \(撤掉末项 词0\) 词1\)/u);
  assert.match(checks, /核1读首 .* \(读首 词0\) 西\)/u);
});

test('不同读数或后继禁止合词，编号错误与空缺不得写进稿中', () => {
  for (const labels of [['空表','东'],['空表','东','东'],['空表','东','西)'],['空表',,'西']]) {
    assert.throws(()=>wordWenz(machine,learned,[],labels));
  }
  for (const change of [
    m => m.read[3][0] = 2, m => m.step[3][0] = 2,
    m => m.read[0][0] = 3, m => delete m.step[0][0], m => m.step[1].pop(),
    m => m.step[0][0] = '1) (出 用 立 伪 (验) () : 空)',
    (_, l) => l.classes[1].pop(), (_, l) => l.classes[1].push(1),
    (_, l) => l.classes.push([]), (_, l) => l.of[2] = 0,
  ]) {
    const pair = structuredClone([machine, learned]);
    change(...pair);
    assert.throws(() => wordWenz(...pair));
    assert.throws(() => wordChecks(...pair));
  }
});

const cli = process.env.WEN_M0;
function native(t) {
  const dir = mkdtempSync(join(tmpdir(), 'word-wenz-'));
  t.after(() => rmSync(dir, {recursive: true, force: true}));
  const body = join(dir, 'words.wenz'), use = join(dir, 'use.wenz');
  return (text,proof,item) => {
    writeFileSync(use,proof);
    writeFileSync(body, text);
    const run = spawnSync(cli, ['explain', '--wenz', body, '--wenz', use,
      '--item', item, '--split', '0', '--render', 'zh', '--json'], {encoding: 'utf8'});
    if (run.error) throw run.error;
    return run;
  };
}

test('另写一稿接着用。只改正文一条分支，核拒绝原证明', {skip: !cli}, t => {
  const checkNative = native(t);
  const source = wordWenz(machine, learned);
  const proof = wordChecks(machine, learned) + `(子 接着用
(出 律 藏 东后添西 (理) () : ((@ 同 1) 读值 (读末 (追加西 (追加东 起点))) 西) :=
  ((@ 同反 1) 读值 西)))
`;
  const check = text=>checkNative(text,proof,'东后添西');
  const ok = check(source);
  assert.equal(ok.status, 0, ok.stderr);
  const result = JSON.parse(ok.stdout);
  assert.equal(result.wall_bits, 0);
  assert.equal(result.telescope_len, 0);
  const altered = source.replace('[词1 () => 词1]', '[词1 () => 词2]');
  assert.notEqual(altered, source);
  const bad = check(altered);
  assert.equal(bad.status, 1);
  assert.match(bad.stderr, /TypeMismatch/u);
  assert.match(bad.stderr, /核1追加东/u);
});

test('在核中重走。拒绝错误的简称和读数碰巧相同的错版词表', {skip: !cli}, t => {
  const check = native(t);
  const {terms,checks} = sources(study(2,0));
  const typo = terms.replace('填东 (理) ([原 : 词态]) : 词态 := (追加东 原)',
    '填东 (理) ([原 : 词态]) : 词态 := (追加西 原)');
  assert.notEqual(typo,terms);
  assert.match(check(typo,checks,'核0读末').stderr,/核0填东.*TypeMismatch/u);
  const lesson = study(4,1), {now} = lesson;
  const good = sources(lesson), small = sources(study(2,1));
  const sentence = usageSource(interpret(now,'填西馆，填东馆，读首项。'),now);
  const contrast = contextSource(lesson,comparePair(lesson,'verb',0,2));
  const valid = check(good.terms,good.checks + sentence + contrast,'核乙');
  assert.equal(valid.status,0,valid.stderr);
  for (const [text,name] of [[sentence,'核读法1'],[contrast,'核乙']]) {
    const wrong = check(small.terms,text,name);
    assert.equal(wrong.status,1);
    assert.match(wrong.stderr,/unbound name .四格双读空表/u);
  }
});
