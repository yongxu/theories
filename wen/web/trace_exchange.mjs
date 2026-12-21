import {keyOf, record} from './reading.mjs';
import {readAtom} from './trace_atoms.mjs';

// The answer belongs to the witness, never to the lookup key. Even when an
// atom reads true, its observed answer may be false in this group of rows.
export function predictor(table, words, atom) {
  const {rows} = table;
  const ids = table.columns.map(c => c.id);
  const keys = rows.map(row => keyOf(record(row, ids)));
  const known = new Map();
  for (const [i, {answer}] of rows.entries()) {
    const value = readAtom(atom, words[i]);
    if (value === null) throw new TypeError('候选读法在第 ' + (i + 1) + ' 行读不出结果。');
    const key = keys[i] + Number(value);
    const prior = known.get(key);
    if (!prior) known.set(key, {answer, witness: i});
    else if (prior.answer !== answer) {
      throw new TypeError('补上这项后，第 ' + (prior.witness + 1) + ' 行与第 ' + (i + 1) + ' 行仍然同读异答。');
    }
  }
  return (row, word) => {
    const value = readAtom(atom, word);
    return value === null ? null : known.get(keys[row] + Number(value));
  };
}

// Try one adjacent exchange with all original readings held fixed. Whether
// that combination can actually occur needs a separate check.
export function exchange(table, words, candidates) {
  const predict = candidates.map(atom => predictor(table, words, atom));
  let best = null, worst = candidates.length;
  for (const [row, source] of words.entries()) {
    positions: for (let at = 0; at + 1 < source.length; at++) {
      if (source[at] === source[at + 1]) continue;
      const word = source.slice();
      [word[at], word[at + 1]] = [source[at + 1], source[at]];
      const votes = [];
      let yes = 0;
      for (const lookup of predict) {
        const vote = lookup(row, word);
        if (!vote) continue positions;
        votes.push(vote);
        if (vote.answer) yes++;
      }
      // Strict improvement rejects unanimity and keeps the earliest tie.
      const larger = Math.max(yes, votes.length - yes);
      if (larger >= worst) continue;
      best = {row, at, word, votes};
      worst = larger;
      if (worst === Math.ceil(candidates.length / 2)) return best;
    }
  }
  return best;
}
