// Compare the extracted text and start lines only. Report path and name changes separately.
export function citationState({before, after}) {
  if (before.header !== after.header) return 'changed';
  return before.line === after.line ? 'same' : 'moved';
}

function location(title, revision, {line, name, path}) {
  return `- ${title}第 ${line} 行 · \`${name}\` · \`git show ${revision}:${path} | cat -n\``;
}

function lean(header) {
  return `\`\`\`lean\n${header}\n\`\`\``;
}

function excerpt(snapshot, item) {
  const {line, column, label, before, after} = item;
  const state = citationState(item);
  let note = {
    changed: '声明头有变，不能直接当作同一句。',
    moved: '声明头文字相同，起始行已变。',
    same: '声明头文字和起始行相同。',
  }[state];
  if (before.path !== after.path) note += '文件路径已变。';
  if (before.name !== after.name) note += '声明全名已变。';
  return [
    `## 原文第 ${line} 行第 ${column} 列 · \`${label}\``,
    note,
    location('旧版', snapshot.before, before) + '\n' + location('新版', snapshot.after, after),
    ...(state === 'changed' ? ['旧版声明头', lean(before.header), '新版声明头'] : []),
    lean(after.header),
  ].join('\n\n');
}

// The frozen article is present at the later revision. Its Lean links cite the earlier one.
export function readingCopy(snapshot, indices) {
  if (!Array.isArray(indices) || !indices.length) throw new TypeError('请至少选择一处引文。');
  const selected = new Set();
  for (const i of indices) {
    if (!Number.isInteger(i) || i < 0 || i >= snapshot.items.length) throw new RangeError('无效的引文序号。');
    if (selected.has(i)) throw new RangeError('同一处引文不能重复选择。');
    selected.add(i);
  }
  const items = indices.map(i => snapshot.items[i]).sort((a, b) => a.line - b.line || a.column - b.column);
  return [
    '# 引文摘录',
    `从仓库根目录运行 \`git show ${snapshot.after}:${snapshot.doc} | cat -n\` 复查原文。同一行可能有多处引用，按列区分。`,
    `仅列所选引文，对照旧版 \`${snapshot.before}\` 和新版 \`${snapshot.after}\`。即使声明头逐字相同，也不能据此认定同义。`,
    '摘录不改写原文，也不对未选引文作判断。勾选仅供复查，不代表同意或授权。',
    ...items.map(item => excerpt(snapshot, item)),
  ].join('\n\n') + '\n';
}
