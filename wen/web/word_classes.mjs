// Snapshot both tables. Visit every index so a missing entry cannot disappear.
function table(rows, n, name, minWidth, maxValue) {
  if (!Array.isArray(rows) || rows.length !== n) throw new TypeError(name + '要为每个状态列出一行。');
  let width;
  return Array.from({length: n}, (_, s) => {
    const row = rows[s];
    if (!Array.isArray(row)) throw new TypeError(name + '第 ' + s + ' 行须为数组。');
    width ??= row.length;
    if (row.length !== width || width < minWidth || width > 8) {
      throw new RangeError(name + '每行列数要相同，须为 ' + minWidth + ' 到 8 列。');
    }
    return Array.from({length: width}, (_, k) => {
      const value = row[k];
      if (!Number.isSafeInteger(value) || value < 0 || value > maxValue) {
        throw new RangeError(name + '[' + s + '][' + k + '] 须为 0 到 ' + maxValue + ' 的整数。');
      }
      return value;
    });
  });
}

function partition(rows) {
  const ids = new Map();
  return rows.map(row => {
    const key = row.join(','); // Only nonnegative integers.
    if (!ids.has(key)) ids.set(key, ids.size);
    return ids.get(key);
  });
}

// Dao.Core.Kernel.Continuation.Same with tests "does question q return v?".
// Layer d agrees on all tests of at most d actions followed by one question.
export function classify(machine) {
  const rows = machine?.step, n = rows?.length;
  if (!Array.isArray(rows) || n < 1 || n > 63) throw new RangeError('请列出 1 到 63 个状态。');
  const step = table(rows, n, '动作表', 0, n - 1);
  const read = table(machine.read, n, '读数表', 1, Number.MAX_SAFE_INTEGER);
  const layers = [partition(read)];
  let of = layers[0];
  for (;;) {
    // Retaining the old class only allows splits. Once stable, agreement
    // is closed under each action, hence under every finite sequence.
    const next = partition(step.map((row, s) => [of[s], ...row.map(t => of[t])]));
    if (next.every((id, s) => id === of[s])) break;
    layers.push(next);
    of = next;
  }
  const classes = [];
  for (const [s, id] of of.entries()) (classes[id] ??= []).push(s);

  function distinguish(i, j) {
    if (![i, j].every(s => Number.isInteger(s) && s >= 0 && s < n)) {
      throw new RangeError('状态编号须为 0 到 ' + (n - 1) + ' 的整数。');
    }
    if (of[i] === of[j]) return null;
    // A first split at positive depth d needs a suffix of exactly d - 1 steps.
    // Take the first action admitting such a suffix, then the first question.
    let depth = layers.findIndex(ids => ids[i] !== ids[j]);
    const actions = [];
    while (depth > 0) {
      const prev = layers[--depth];
      const a = step[i].findIndex((t, k) => prev[t] !== prev[step[j][k]]);
      actions.push(a);
      i = step[i][a];
      j = step[j][a];
    }
    const question = read[i].findIndex((v, q) => v !== read[j][q]);
    return {actions, question, left: read[i][question], right: read[j][question]};
  }

  return Object.freeze({classes: Object.freeze(classes.map(Object.freeze)), of: Object.freeze(of), distinguish});
}
