// Cross-read a validated claim from its quoted phrases and the gaps between
// them. Do not call parseClaim, resolveClaim or projectClaim in this reader.
// Ranges are [start,end) UTF-16 offsets into the *original* sentence.
import {serializeClaim} from './claim_record.mjs';
import {emitClaim} from './claim_wenz.mjs';

function requireMatch(ok, part) {
  if (!ok) throw new Error(`单句复读不一致（${part}）。请核对原句、选列和证明。`);
}

function locate(entries, phrase) {
  const matches = entries.filter(entry => entry.label === phrase.text);
  requireMatch(matches.length === 1, phrase.text);
  return {...phrase, id: matches[0].id};
}

export function readBack(record, rule) {
  const {sentence, meaning, bundle: {current: table}} = record;
  const phrases = [], gaps = [];
  let end = 0;
  for (const match of sentence.matchAll(/「([^「」]+)」/gu)) {
    gaps.push(sentence.slice(end, match.index).trim());
    end = match.index + match[0].length;
    phrases.push({text: match[1], start: match.index + 1, end: end - 1});
  }
  requireMatch(phrases.length >= 2 && ['', '。'].includes(sentence.slice(end).trim()), '句末');
  const start = gaps.shift();
  let mode, result, choice;
  if (start === '只要' || start === '只有') {
    mode = start === '只要' ? 'if' : 'onlyIf';
    const tail = gaps.pop();
    requireMatch((mode === 'if' ? /^[，,]\s*就\s*(能选)?$/u : /^[，,]\s*才\s*(能选)?$/u).test(tail), '方向');
    choice = tail.endsWith('能选');
    result = phrases.pop();
  } else {
    requireMatch((start === '' || start === '能选') && gaps.shift() === '当且仅当', '双向');
    choice = start === '能选';
    mode = 'iff';
    result = phrases.shift();
  }
  requireMatch(gaps.every(gap => gap === '且') && mode === rule.mode, '连接');
  const inputs = phrases.map(phrase => locate(table.columns, phrase));
  requireMatch(inputs.length === rule.columns.length &&
    inputs.every(({id}, i) => id === rule.columns[i]), '条件列');
  const action = table.actions ? locate(table.actions, result).id : null;
  requireMatch((!choice || action !== null) && rule.action === action &&
    (action ?? result.text) === meaning, '结果释义');
  const rows = table.rows.map(row => ({
    id: row.id, conditions: inputs.map(({id}) => row.values[id]),
    outcome: action === null ? row.answer : row.ok[action],
  }));
  const connector = mode === 'if' ? '只要' : mode === 'onlyIf' ? '只有' : '当且仅当';
  const pos = sentence.indexOf(connector, mode === 'iff' ? result.end + 1 : 0);
  return {
    direction: {text: connector, start: pos, end: pos + connector.length},
    inputs, result: {...result, action}, projection: {mode, rows},
  };
}

// Check the declarations, not the explanatory comments. Check every input,
// even when two columns agree or a false conjunct hides a changed reading.
export function checkStatements(source, {mode, rows}) {
  const lines = source.split('\n');
  let i = 0;
  function next() {
    while (i < lines.length && (!lines[i] || lines[i].startsWith(';'))) i++;
    return lines[i++];
  }
  requireMatch(next() === '(子 逐行核查', '单元');
  const names = rows.map(({id, conditions, outcome}, index) => {
    requireMatch([outcome, ...conditions].every(v => typeof v === 'boolean'), id);
    const name = '行' + (index + 1), c = name + '条件', y = name + '结果';
    function readValues(key, values) {
      const row = next();
      const [first, ...rest] = values.map(v => v ? '真然' : '假然');
      const term = '(然合 '.repeat(rest.length) + first + rest.map(v => ' ' + v + ')').join('');
      requireMatch(row === `(出 用 透 ${key} (理) () : 理境 := (然真 ${term}))`, key);
      return i;
    }
    const conditionLine = readValues(c, conditions);
    const resultLine = readValues(y, [outcome]);
    const forward = `(箭 ${c} ${y})`, backward = `(箭 ${y} ${c})`;
    const goal = mode === 'iff' ? `(合 ${forward} ${backward})` : mode === 'if' ? forward : backward;
    const yes = conditions.every(Boolean);
    const refuted = mode === 'iff' ? yes !== outcome : mode === 'if' ? yes && !outcome : outcome && !yes;
    const type = refuted ? `(非 ${goal})` : goal;
    const item = name + '判定';
    requireMatch(next() === `(出 律 藏 ${item} (理) () : ${type} :=`, item);
    const statementLine = i;
    // Only the native checker can establish the proof. One proof per line.
    requireMatch(next()?.startsWith('  ('), item);
    return {id, item, conditionLine, resultLine, statementLine, proofLine: i, refuted};
  });
  requireMatch(next() === ')' && next() === undefined, '单元结尾');
  return names;
}

// Reordering JSON object members is immaterial. Arrays and exact spelling
// are preserved. Only the digest enters a comment; the kernel sees no labels.
function sorted(_key, value) {
  if (value && typeof value === 'object' && !Array.isArray(value)) {
    return Object.fromEntries(Object.keys(value).sort().map(key => [key, value[key]]));
  }
  return value;
}

export async function bindClaim(record, rule) {
  const wire = JSON.parse(serializeClaim(record));
  const reading = readBack(record, rule);
  const generated = emitClaim(record.bundle.current, rule);
  if (!globalThis.crypto?.subtle) throw new Error('此处无法核对原稿摘要，请在本机工作台或命令行导出。');
  const bytes = new TextEncoder().encode(JSON.stringify(wire, sorted));
  const hash = await crypto.subtle.digest('SHA-256', bytes);
  const recordSha256 = Array.from(new Uint8Array(hash), b => b.toString(16).padStart(2, '0')).join('');
  const source = `; wen-claim-v1 sha256 ${recordSha256}\n` + generated.source;
  const statements = checkStatements(source, reading.projection);
  return {...generated, source, trace: {recordSha256, ...reading, statements}};
}

// A reader may confirm a new meaning, but changing a label never updates data.
export function meaningWarning(previous, current) {
  if (!previous || previous.bundle.current.actions || current.bundle.current.actions ||
      previous.meaning === current.meaning) return '';
  const old = new Map(previous.bundle.current.rows.map(row => [row.id, row.answer]));
  const same = current.bundle.current.rows.filter(row =>
    typeof row.answer === 'boolean' && old.get(row.id) === row.answer);
  if (!same.length) return '';
  return `“是”从「${previous.meaning}」改为「${current.meaning}」。${same.length} 行的编号和答案仍相同（如 ${same[0].id}）。请逐行核对，改词不会自动取反。`;
}
