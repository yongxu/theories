import assert from 'node:assert/strict';
import test from 'node:test';
import {formatClaim, parseClaim} from '../web/claim_parse.mjs';

function rejects(text, message, selection, start = text.lastIndexOf(selection)) {
  assert.throws(() => parseClaim(text), error => {
    assert.ok(error instanceof SyntaxError);
    assert.match(error.message, message);
    assert.equal(error.start, start);
    assert.equal(error.end, start + selection.length);
    assert.equal(text.slice(error.start, error.end), selection);
    return true;
  });
}

test('三种句式保留同一组条件与结果，方向只由句式决定', () => {
  const cases = [
    ['if', '只要「已到站」且「码有效」，就「现在能取件」。'],
    ['onlyIf', '只有「已到站」且「码有效」，才「现在能取件」。'],
    ['iff', '「现在能取件」当且仅当「已到站」且「码有效」。'],
  ];
  for (const [mode, source] of cases) {
    const claim = {mode, conditions: ['已到站', '码有效'], outcome: '现在能取件'};
    assert.deepEqual(parseClaim(source), claim);
    assert.equal(formatClaim(claim), source);
    const single = {...claim, conditions: ['码有效']};
    assert.deepEqual(parseClaim(formatClaim(single)), single);
  }
});

test('仅在结果前明写“能选”时保留行动标记，三种方向都能原样往返', () => {
  for (const [mode, source] of [
    ['if', '只要「早上能排练」，就能选「中午」。'],
    ['onlyIf', '只有「早上能排练」，才能选「中午」。'],
    ['iff', '能选「中午」当且仅当「早上能排练」。'],
  ]) {
    const claim = {mode, conditions: ['早上能排练'], outcome: '中午'};
    assert.deepEqual(parseClaim(source), {...claim, choice: true});
    assert.equal(formatClaim({...claim, choice: true}), source);
    assert.deepEqual(parseClaim(source.replace('能选', '')), claim);
    assert.equal(formatClaim(claim), source.replace('能选', ''));
  }
  assert.deepEqual(parseClaim('只要「能选早上」，就「能选中午」。'),
    {mode: 'if', conditions: ['能选早上'], outcome: '能选中午'});
  assert.equal(formatClaim(parseClaim('只有「甲」且「乙」, 才 能选 「中午」')), '只有「甲」且「乙」，才能选「中午」。');
});

test('行动前缀只认“能选”，不猜测或丢弃其他动词', () => {
  rejects('只要「早上能排练」，就必须选「中午」。', /能选/, '必');
  rejects('只有「早上能排练」，才能选择「中午」。', /行动/, '择');
  rejects('应选「中午」当且仅当「早上能排练」。', /能选/, '应');
  rejects('只要能选「早上」，就「中午」。', /条件/, '能');
  rejects('只要「早上能排练」，就能选能选「中午」。', /行动/, '能');
  assert.throws(() => formatClaim({mode: 'if', conditions: ['甲'], outcome: '乙', choice: '应选'}), /能选/);
});

test('只规范引号外的空白和标点，引号内的词不另作解释', () => {
  const source = '\n 只有　「 水位，且只要。 」 且 \t「e\u0301」, 才「é」 ';
  const claim = parseClaim(source);
  assert.deepEqual(claim, {mode: 'onlyIf', conditions: [' 水位，且只要。 ', 'e\u0301'], outcome: 'é'});
  assert.equal(formatClaim(claim), '只有「 水位，且只要。 」且「e\u0301」，才「é」。');
  assert.deepEqual(parseClaim('「有回执」 当且仅当 「有回执」'), {
    mode: 'iff', conditions: ['有回执'], outcome: '有回执',
  });
});

test('错配的关联词停在原字，保留开头空白和非 BMP 字符的 UTF-16 偏移', () => {
  rejects('  只要「📦已到」，才「能取」。', /只要.*就/, '才');
  rejects('只有「📦已到」，就「能取」。', /只有.*才/, '就');
  rejects('「有水」当且「有雨」。', /当且仅当/, '当');
  rejects('如果「有水」，就「有雨」。', /只要/, '如');
  rejects('只要「水清」或「有鱼」，就「宜游」。', /且/, '或');
  rejects('只要「水清」就「宜游」。', /逗号/, '就');
  rejects('只有「有雨」，才🌱生长。', /结果/, '🌱');
});

test('拒绝重复条件、空项、漏写或嵌套的引号和额外句子', () => {
  rejects('只有「开门」且「开门」，才「能取」。', /重复/, '开门');
  rejects('只要「」，就「能取」。', /留空/, '「」');
  rejects('「　 」当且仅当「开门」。', /留空/, '　 ');
  rejects('只要「开门」，就「能取', /右引号/, '「');
  rejects('只有「开「门」」，才「能取」。', /套/, '「', 4);
  rejects('只有「开门」且，才「能取」。', /条件/, '，');
  rejects('只要「甲」，就「乙」。 只有「甲」，才「乙」。 ', /一句/, '只有「甲」，才「乙」。');
  rejects('只要「甲」，就「乙」「丙」', /一句/, '「丙」');
  rejects('只要「甲」，就', /结果/, '');
  rejects('', /只要/, '');
  for (const line of ['\n', '\r', '\u2028', '\u2029']) {
    rejects(`只要「甲${line}乙」，就「丙」。`, /换行/, line);
  }
  rejects('只要「甲\uD800」，就「丙」。', /字符/, '\uD800');
});

test('上限按条件数与标签码点数计算，标出第一个超额项', () => {
  const conditions = Array.from({length: 12}, (_, i) => `指标${i + 1}`);
  const outcome = '𠀀'.repeat(500);
  const claim = {mode: 'iff', conditions, outcome};
  const source = formatClaim(claim);
  assert.deepEqual(parseClaim(source), claim);
  rejects(source.slice(0, -1) + '且「指标13」。', /12/, '指标13');
  rejects(`「${outcome}🍂」当且仅当「有风」。`, /500/, '🍂');
});

test('格式化拒绝未知模式和不能原样往返的标签', () => {
  const claim = {mode: 'if', conditions: ['有风'], outcome: '叶动'};
  for (const invalid of [
    {mode: 'then'}, {conditions: []}, {conditions: ['有风', '有风']}, {conditions: '有风'},
    {conditions: ['甲」且「乙']}, {conditions: [null]}, {conditions: new Array(1)},
    {outcome: '叶\n动'}, {outcome: ' '}, {outcome: '雨'.repeat(501)}, {outcome: undefined},
    {conditions: Array.from({length: 13}, (_, i) => String(i))},
  ]) assert.throws(() => formatClaim({...claim, ...invalid}), SyntaxError);
  assert.throws(() => parseClaim(null), SyntaxError);
  assert.throws(() => formatClaim(null), SyntaxError);
});
