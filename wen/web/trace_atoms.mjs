function checkName(name) {
  if (typeof name !== 'string' || !name.length) throw new TypeError('事件名须为非空字符串。');
}

function checkWord(word, names = new Set()) {
  if (!Array.isArray(word)) throw new TypeError('请按先后顺序列出这条记录中的事件。');
  if (word.length > 32) throw new RangeError('每条记录最多 32 步。');
  for (const name of word) {
    checkName(name);
    names.add(name);
    if (names.size > 8) throw new RangeError('全部记录合计最多 8 种事件。');
  }
}

// Only pre-question events enter here. Even identical readings on all
// supplied words do not make two questions interchangeable on a new word.
export function atoms(words) {
  if (!Array.isArray(words)) throw new TypeError('请列出提问前的记录。');
  if (!words.length || words.length > 128) throw new RangeError('请给出 1 到 128 条记录。');
  const names = new Set();
  for (const word of words) checkWord(word, names);

  const events = [...names];
  const result = events.map(a => ({kind: 'seen', a}));
  for (const [i, a] of events.entries()) {
    for (let j = i + 1; j < events.length; j++) {
      const b = events[j];
      result.push({kind: 'first', a, b}, {kind: 'last', a, b});
    }
  }
  return result;
}

export function readAtom(atom, word) {
  checkWord(word);
  const {kind, a, b} = atom;
  checkName(a);
  if (kind === 'seen') return word.includes(a);
  if (kind !== 'first' && kind !== 'last') throw new TypeError('只能问是否出现、首次先后或末次先后。');
  checkName(b);
  if (a === b) throw new TypeError('请用两种不同的事件比较先后。');
  const i = kind === 'first' ? word.indexOf(a) : word.lastIndexOf(a);
  const j = kind === 'first' ? word.indexOf(b) : word.lastIndexOf(b);
  return i < 0 || j < 0 ? null : i < j;
}
