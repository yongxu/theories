import {observations} from './reason_evidence.mjs';
import {atoms,readAtom} from './trace_atoms.mjs';
import {exchange} from './trace_exchange.mjs';
import {keyOf,record,schema} from './reading.mjs';
import {serializeClaim,resolveClaim} from './claim_record.mjs';
import {formatClaim} from './claim_parse.mjs';
import {assessClaim} from './claim_logic.mjs';

// The old table supplies constraints, never a name for the missing bit.
// A single total bit repairs the old table iff it separates *every* such pair.
export function conflicts(table) {
  const evidence = observations(table);
  const groups = new Map();
  const pairs = [];
  for (const [i,row] of table.rows.entries()) {
    const values = record(row,evidence.ids);
    if (!values || row.answer === null) continue;
    const key = keyOf(values);
    if (!groups.has(key)) groups.set(key,[[],[]]);
    const group = groups.get(key);
    const answer = Number(row.answer);
    for (const j of group[1-answer]) pairs.push(answer ? [i,j] : [j,i]);
    group[answer].push(i);
  }
  return {pairs, ignored:evidence.ignored};
}

export function diagnose(table,words) {
  const {pairs,ignored} = conflicts(table);
  if (ignored.length) throw new TypeError('请先补齐全部旧读数和结果，不能丢掉缺项行再找区别。');
  if (words.length !== table.rows.length) throw new TypeError('每件事都要有一份结果揭晓前的记录。');
  const questions = atoms(words);
  const result = {pairs,tests:[],candidates:[],probe:null,identical:null};
  if (!pairs.length) return result;
  result.identical = pairs.find(([a,b]) => words[a].length === words[b].length &&
    words[a].every((x,j) => x === words[b][j])) ?? null;
  for (const atom of questions) {
    const readings = words.map(word => readAtom(atom,word));
    const missing = readings.indexOf(null);
    const collision = pairs.find(([a,b]) => readings[a] !== null && readings[a] === readings[b]) ?? null;
    result.tests.push({atom,missing,collision});
    if (missing < 0 && !collision) result.candidates.push(atom);
  }
  if (result.candidates.length > 1) result.probe = exchange(table,words,result.candidates);
  return result;
}

// The label is itself a condition inside 「...」. Keep each literal
// distinguishable even when an event contains a delimiter or escape.
function quote(s) {
  const text = JSON.stringify(s).slice(1,-1).replace(/[「」“”\u0085\u2028\u2029]/gu,
    ch => '\\u' + ch.charCodeAt(0).toString(16).padStart(4,'0'));
  return '“' + text + '”';
}

export function title(atom) {
  if (atom.kind === 'seen') return '出现过' + quote(atom.a);
  const which = atom.kind === 'first' ? '第一次' : '最后一次';
  return quote(atom.a) + which + '出现早于' + quote(atom.b) + which + '出现';
}

// The new column records a proposed distinction, not a permission to see it.
// Keep the previous *current* table as the immediate comparison.
export function extend(claim,words,atom) {
  if (claim.bundle.schema !== schema) throw new TypeError('请用真假表单句。');
  const source = claim.bundle.current;
  if (source.columns.length > 3) throw new RangeError('请用一至三列旧条件，留一列给新发现。');
  const {candidates} = diagnose(source,words);
  const match = candidates.find(c => c.kind === atom?.kind && c.a === atom.a && c.b === atom.b);
  if (!match) throw new TypeError('这一项不能独自分开现表全部冲突。');
  const label = title(match);
  if (source.columns.some(c => c.label === label)) throw new TypeError('新问法与已有条件同名，请先核对原列的含义。');
  const before = structuredClone(source), current = structuredClone(source);
  let i = 1;
  while (source.columns.some(c => c.id === 'trace' + i)) i++;
  const id = 'trace' + i;
  current.columns.push({id,label});
  current.rows.forEach((row,j) => { row.values[id] = readAtom(match,words[j]); });
  const next = {...claim,bundle:{schema,before,current}};
  serializeClaim(next);
  return next;
}

// Try the stronger claim that the new bit alone is equivalent to the answer.
// The original sentence and the appended-column record are never changed.
export function asSentence(extended,atom) {
  const proposal = structuredClone(extended), t = proposal.bundle.current;
  const col = t.columns.at(-1);
  if (col.label !== title(atom)) throw new TypeError('请核对补入的条件与这一问。');
  const reverse = t.rows.every(row => row.values[col.id] !== row.answer);
  if (reverse) {
    const label = atom.kind === 'seen' ? '未出现过' + quote(atom.a) :
      title({kind:atom.kind,a:atom.b,b:atom.a});
    let suffix = 1;
    col.label = label;
    while (t.columns.some(c => c !== col && c.label === col.label)) col.label = label + '（' + (++suffix) + '）';
    for (const row of t.rows) row.values[col.id] = !row.values[col.id];
  }
  proposal.sentence = formatClaim({mode:'iff',conditions:[col.label],outcome:proposal.meaning});
  t.question = proposal.meaning;
  const result = assessClaim(t,resolveClaim(proposal));
  const alone = conflicts({...t,columns:[col]}).pairs[0] ?? null;
  return {proposal,reverse,result,alone};
}
