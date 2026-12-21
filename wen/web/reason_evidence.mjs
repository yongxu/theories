import {record} from './reading.mjs';

function inputCount(n) {
  if (!Number.isInteger(n) || n < 1 || n > 4) throw new RangeError('请用 1 到 4 列条件比较解释。');
  return 1 << n;
}

// Column j supplies bit j of the input index. A function has one answer bit
// at each such index. Only the validated table's IDs and flags are needed.
export function valuesAt(ids, index) {
  const size = inputCount(ids.length);
  if (!Number.isInteger(index) || index < 0 || index >= size) throw new RangeError('条件组合编号超出范围。');
  return Object.fromEntries(ids.map((id, j) => [id, Boolean(index & (1 << j))]));
}

export function observations(table) {
  const n = table.columns.length;
  inputCount(n);
  const ids = table.columns.map(c => c.id);
  const ignored = [], positives = [], firstNo = new Map();
  let yes = 0, no = 0;
  for (const row of table.rows) {
    const values = record(row, ids);
    if (!values || typeof row.answer !== 'boolean') {
      ignored.push(row.id);
      continue;
    }
    if (values.some(v => typeof v !== 'boolean')) throw new TypeError('条件读数须为真假或未填。');
    const index = values.reduce((bits, value, j) => bits | (Number(value) << j), 0);
    const bit = 1 << index;
    if (row.answer) {
      yes |= bit;
      positives.push([bit, row.id]);
    } else {
      no |= bit;
      if (!firstNo.has(bit)) firstNo.set(bit, row.id);
    }
  }
  // Match the reading table's first conflicting yes, then its first no.
  const hit = positives.find(([bit]) => firstNo.has(bit));
  const conflict = hit ? [hit[1], firstNo.get(hit[0])] : null;
  return {n, ids, yes, no, ignored, conflict};
}

// Minimize the larger surviving set after this one answer only.
export function nextProbe(n, bitsList, known) {
  const size = inputCount(n);
  const valid = bits => Number.isInteger(bits) && bits >= 0 && bits < (1 << size);
  const candidates = [...bitsList];
  if (!valid(known) || !candidates.every(valid) || new Set(candidates).size !== candidates.length) {
    throw new TypeError('请核对已知组合与互不重复的候选真值表。');
  }
  let best = null, worst = candidates.length;
  for (let index = 0; index < size; index++) {
    const bit = 1 << index;
    if (known & bit) continue;
    let yesCount = 0, yesBits, noBits;
    for (const bits of candidates) {
      if (bits & bit) {
        yesCount++;
        yesBits ??= bits;
      } else noBits ??= bits;
    }
    const noCount = candidates.length - yesCount;
    const larger = Math.max(yesCount, noCount);
    // A strict improvement excludes unanimous answers and preserves ties.
    if (larger >= worst) continue;
    worst = larger;
    best = {index, yesCount, noCount, yesBits, noBits};
    if (worst === Math.ceil(candidates.length / 2)) break;
  }
  return best;
}

// What alone makes this particular explanation answer as it does? Find a
// smallest set of readings whose every completion receives the same answer.
export function support(n, bits, index) {
  const size = inputCount(n);
  if (!Number.isInteger(bits) || bits < 0 || bits >= 2 ** size ||
      !Number.isInteger(index) || index < 0 || index >= size) throw new RangeError('请核对答法和组合编号。');
  const opposite = [];
  for (let i = 0; i < size; i++) if (((bits >> i) ^ (bits >> index)) & 1) opposite.push(i ^ index);
  let best = size - 1, count = n;
  for (let mask = 0; mask < size; mask++) {
    if (!opposite.every(diff => (diff & mask) !== 0)) continue;
    const mentions = mask.toString(2).split('1').length - 1;
    if (mentions < count) { best = mask; count = mentions; }
  }
  return best;
}
