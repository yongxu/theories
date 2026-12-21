import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {mkdtempSync, rmSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import test from 'node:test';
import {nativeAction, printDefinition, readDefinition} from '../web/letter_native.mjs';
import {sources, study} from '../web/word_study.mjs';
import {actions} from '../web/word_wenz.mjs';

const call = (name, ...args) => ({name, args});
const east = call('追加东'), west = call('追加西');
const twice = {name:'叠', args:['甲'], body:[call('甲'), call('甲')]};
const swap = {name:'交换', args:['甲','乙'], body:[call('乙'), call('甲')]};
const two = {name:'两东', args:[], body:[call('叠', east)]};
const four = {name:'四东', args:[], body:[call('叠', call('两东'))]};

test('动作参数留作函数，原表只传给整步，先写的动作先执行', () => {
  assert.equal(printDefinition(twice),
    '(出 用 透 新字叠 (理) ([新字甲 : (箭 词态 词态)] [原 : 词态]) : 词态 := (新字甲 (新字甲 原)))');
  assert.equal(printDefinition(swap),
    '(出 用 透 新字交换 (理) ([新字甲 : (箭 词态 词态)] [新字乙 : (箭 词态 词态)] [原 : 词态]) : 词态 := (新字甲 (新字乙 原)))');
  assert.equal(printDefinition(four),
    '(出 用 透 新字四东 (理) ([原 : 词态]) : 词态 := (新字叠 新字两东 原))');
  assert.equal(nativeAction(call('交换', call('叠', east), west), '(只填东 起点)'),
    '(新字交换 (新字叠 追加东) 追加西 (只填东 起点))');
  for (const name of actions) assert.equal(nativeAction(call(name), '原'), '(' + name + ' 原)');
});

test('只读正文即可还原次序、空位、同名引用和嵌套，用户名字可含前缀或碰到核关键字', () => {
  const defs = [twice, swap, two, four, {name:'歇', args:[], body:[]},
    {name:'同', args:['原','新字甲','理境'], body:[call('原'), call('交换', call('新字甲'),
      call('叠', call('理境'))), call('四东'), call('歇')]}];
  assert.deepEqual(defs.map(printDefinition).map(readDefinition), defs);
  const changed = printDefinition(two).replace('追加东', '追加西');
  assert.deepEqual(readDefinition(changed), {...two, body:[call('叠', west)]});
});

test('拒绝旁注、额外声明、换类型、偷换起点或去掉前缀，不能悄悄读成原稿', () => {
  const line = printDefinition(twice);
  for (const bad of [null, '', line + '\n', line + '; 仍叫叠', line + line, line.replace('用 透', '用 藏'),
    line.replace('(理)', '(验)'), line.replace('箭 词态 词态', '箭 词态 读值'), line.replace(' 原)', ' 起点)'),
    line.replace('(新字甲 ', '(甲 '), line.replace('[新字甲', '[甲'), line.replace(' 原)', ' (原))'),
    line.replace(' : 词态 :=', ' :  词态 :='), printDefinition(two).replace('追加东', '新字追加东')]) {
    assert.throws(() => readDefinition(bad));
  }
  for (const input of ['原) (清空 原', '起点 ;', '起点 起点', '']) assert.throws(() => nativeAction(east, input));
});

test('书写和读回都限长、限深，拒绝稀疏数组和循环项', () => {
  let term = east;
  for (let i = 0; i < 8; i++) term = call('叠', term);
  const limit = {name:'满', args:['甲','乙','丙'], body:Array(16).fill(term)};
  assert.deepEqual(readDefinition(printDefinition(limit)), limit);
  const cycle = call('叠');
  cycle.args.push(cycle);
  for (const def of [{...limit, body:[...limit.body, east]}, {...limit, args:['甲','乙','丙','丁']},
    {...limit, args:['甲','甲']}, {...limit, name:'字) (甲'}, {...limit, name:'追加东'},
    {...limit, body:[call('叠', term)]}, {...limit, body:[cycle]}, {...limit, body:[,east]},
    {...limit, body:[{name:'叠',args:[,east]}]}]) assert.throws(() => printDefinition(def));
  const idle = printDefinition({name:'歇', args:[], body:[]});
  for (const n of [17, 1000, 10000]) {
    const bad = idle.replace(':= 原', ':= ' + '(追加东 '.repeat(n) + '原' + ')'.repeat(n));
    assert.throws(() => readDefinition(bad));
  }
});

const cli = process.env.WEN_M0;
test('另稿用原生字证明首项，四东须挤掉原来的西。只改上游的叠，核须拒收旧证明', {skip:!cli}, t => {
  const dir = mkdtempSync(join(tmpdir(), 'letter-native-'));
  t.after(() => rmSync(dir, {recursive:true, force:true}));
  const words = join(dir, 'words.wenz'), use = join(dir, 'use.wenz');
  const {terms} = sources(study(4,1));
  const source = terms.replace(/\)\n$/u, [twice, swap, two, four].map(printDefinition).join('\n') + '\n)\n');
  // Handwritten second unit. Its expectations do not go through the JS printer.
  writeFileSync(use, `(子 继续写
(出 用 透 西东 (理) ([原 : 词态]) : 词态 := (新字交换 追加东 追加西 原))
(出 律 藏 核交换 (理) () : ((@ 同 1) 读值 (读首 (西东 起点)) 西) := ((@ 同反 1) 读值 西))
(出 律 藏 核四东 (理) () : ((@ 同 1) 读值 (读首 (新字四东 (追加西 起点))) 东) := ((@ 同反 1) 读值 东))
(出 律 藏 核嵌套 (理) () : ((@ 同 1) 读值 (读首 (新字叠 (新字叠 追加东) (追加西 起点))) 东) := ((@ 同反 1) 读值 东)))
`);
  function check(text) {
    writeFileSync(words, text);
    const run = spawnSync(cli, ['explain', '--wenz', words, '--wenz', use, '--item', '核嵌套',
      '--split', '0', '--render', 'zh', '--json'], {encoding:'utf8'});
    if (run.error) throw run.error;
    return run;
  }
  const ok = check(source);
  assert.equal(ok.status, 0, ok.stderr);
  assert.equal(JSON.parse(ok.stdout).wall_bits, 0);
  const wrong = check(source.replace('(新字甲 (新字甲 原))', '(新字甲 原)'));
  assert.equal(wrong.status, 1, wrong.stderr);
  assert.match(wrong.stderr, /核四东.*TypeMismatch/u);
});
