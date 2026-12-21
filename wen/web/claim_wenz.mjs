// The projection supplies raw Booleans, never an assessed verdict. The kernel
// reduces each conjunction and checks either the proposition or its negation.
import {projectClaim} from './claim_record.mjs';
import {maxColumns, maxRows} from './reading.mjs';

const direction = {if: '条件 → 结果', onlyIf: '结果 → 条件', iff: '条件 ↔ 结果'};
const literal = value => value ? '真然' : '假然';
const flag = value => value ? '是' : '否';
const prove = (type, proof) => ({type, proof, refuted: false});
const refute = (type, proof) => ({type: `(非 ${type})`, proof, refuted: true});

function implication(from, to) {
  const type = `(箭 ${from.name} ${to.name})`;
  // When both normalize to 空, the identity function suffices.
  const proof = from.value && !to.value ? null
    : `(函 ([据 : ${from.name}]) ${to.value ? '真立' : '据'})`;
  return {type, proof};
}

function decision(mode, condition, outcome) {
  const forward = implication(condition, outcome);
  const reverse = implication(outcome, condition);
  if (mode !== 'iff') {
    const {type, proof} = mode === 'if' ? forward : reverse;
    return proof ? prove(type, proof) : refute(type, `(函 ([推 : ${type}]) (推 真立))`);
  }
  const sides = `${forward.type} ${reverse.type}`;
  const type = `(合 ${sides})`;
  if (forward.proof && reverse.proof) {
    return prove(type, `(合立 ${sides} ${forward.proof} ${reverse.proof})`);
  }
  const refuted = forward.proof ? '合右' : '合左';
  return refute(type, `(函 ([双向 : ${type}]) (${refuted} ${sides} 双向 真立))`);
}

// Only validated identifiers enter comments. Arbitrary labels, the original
// sentence and the context never enter the source, even as comments.
function id(value) {
  if (typeof value !== 'string' || !/^[a-z][a-z0-9_]{0,31}$/u.test(value)) {
    throw new TypeError('导出《文》需要合法的行、列和行动编号。');
  }
  return value;
}

export function emitClaim(table, rule) {
  const {mode, rows} = projectClaim(table, rule);
  const columns = rule.columns.map(id);
  const result = rule.action === null ? 'answer' : `ok[${id(rule.action)}]`;
  if (!rows.length || rows.length > maxRows || columns.length > maxColumns) {
    throw new RangeError(`导出《文》需 1 至 ${maxRows} 行、1 至 ${maxColumns} 个条件。仅核对选中的列和结果。`);
  }
  const counterexamples = [];
  const lines = [
    '; 只核对下列布尔值之间的关系。请另核对原表、选列和原句。',
    `; 方向 ${mode}（${direction[mode]}）。判定外层有「非」代表此行给出反例。`,
    '; 前件为否时，蕴含可以成立，这一行不提供正例。',
    '(子 逐行核查',
  ];
  for (const [i, row] of rows.entries()) {
    const key = `行${i + 1}`;
    const readings = columns.map((col, j) => `${col}=${flag(row.conditions[j])}`);
    const condition = {name: key + '条件', value: row.conditions.every(Boolean)};
    const outcome = {name: key + '结果', value: row.outcome};
    const conjunction = row.conditions.map(literal).reduce((a, b) => `(然合 ${a} ${b})`);
    const {type, proof, refuted} = decision(mode, condition, outcome);
    const rowId = id(row.id);
    if (refuted) counterexamples.push(rowId);
    lines.push('',
      `; ${key}（${rowId}）  ${readings.join(' ')}  ${result}=${flag(row.outcome)}`,
      `(出 用 透 ${condition.name} (理) () : 理境 := (然真 ${conjunction}))`,
      `(出 用 透 ${outcome.name} (理) () : 理境 := (然真 ${literal(row.outcome)}))`,
      `(出 律 藏 ${key}判定 (理) () : ${type} :=`,
      `  ${proof})`);
  }
  return {source: [...lines, ')', ''].join('\n'), counterexamples};
}

export function claimWenz(table, rule) {
  return emitClaim(table, rule).source;
}
