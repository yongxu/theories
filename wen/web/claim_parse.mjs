// Labels are opaque. In particular, “只有…才…” changes the direction of
// implication, while leaving the names of the observations and outcome intact.
const maxConditions = 12;
const maxLabel = 500;

function fail(message, start = 0, end = start) {
  throw Object.assign(new SyntaxError(message), {start, end});
}

// Only conditions share a namespace. An independently recorded outcome may
// have the same wording as a condition.
function checkLabel(value, role, seen, start = 0) {
  if (typeof value !== 'string') fail(`${role}须是文字。`);
  let pos = start, count = 0;
  for (const ch of value) {
    const end = pos + ch.length;
    if (ch === '「' || ch === '」') fail(`${role}里不能再套「」。请检查引号是否成对。`, pos, end);
    if (/[\n\r\v\f\u0085\u2028\u2029]/u.test(ch)) fail(`${role}里不能换行。`, pos, end);
    if (/[\uD800-\uDFFF]/u.test(ch)) fail(`${role}里有不完整的字符，请重新输入。`, pos, end);
    if (++count > maxLabel) fail(`每个${role}最多写 ${maxLabel} 个字符。`, pos, start + value.length);
    pos = end;
  }
  if (!value.trim()) fail(`请在「」内写出${role}，不能留空。`, start, pos);
  if (seen?.has(value)) fail('这个条件已经写过，请删去重复项或写清区别。', start, pos);
  if (seen?.size === maxConditions) fail(`一句最多写 ${maxConditions} 个条件。`, start, pos);
  seen?.add(value);
}

/** Errors use half-open UTF-16 offsets suitable for textarea.setSelectionRange. */
export function parseClaim(text) {
  if (typeof text !== 'string') fail('请写一句话。');
  let pos = 0;
  function space() {
    while (pos < text.length && /\s/u.test(text[pos])) pos++;
  }
  function take(token) {
    space();
    if (!text.startsWith(token, pos)) return false;
    pos += token.length;
    return true;
  }
  function expected(message) {
    const width = text.codePointAt(pos) > 0xffff ? 2 : 1;
    fail(message, pos, Math.min(pos + width, text.length));
  }
  function read(role, seen) {
    if (!take('「')) expected(`请用「」括起${role}。`);
    const end = text.indexOf('」', pos);
    if (end < 0) fail(`这个${role}缺少右引号“」”。`, pos - 1, pos);
    if (end === pos) fail(`请在「」内写出${role}，不能留空。`, pos - 1, pos + 1);
    const value = text.slice(pos, end);
    checkLabel(value, role, seen, pos);
    pos = end + 1;
    return value;
  }

  let mode, outcome, choice;
  function readOutcome() {
    choice = take('能选');
    if (!choice && text[pos] !== '「') expected('请写「结果」或能选「行动」。');
    return read(choice ? '行动' : '结果');
  }
  if (take('只要')) mode = 'if';
  else if (take('只有')) mode = 'onlyIf';
  else if (text[pos] === '「' || text.startsWith('能选', pos)) {
    mode = 'iff';
    outcome = readOutcome();
    if (!take('当且仅当')) expected('结果后请写“当且仅当”，再写条件。');
  } else expected('请用“只要”“只有”起句，或在“当且仅当”前写「结果」或能选「行动」。');

  const conditions = [], seen = new Set();
  do {
    conditions.push(read('条件', seen));
  } while (take('且'));
  if (mode !== 'iff') {
    if (!take('，') && !take(',')) expected('多个条件用“且”连接。条件写完后请加逗号。');
    if (mode === 'if' && !take('就')) expected('“只要”应接“就”。“只有…才…”说的是反方向。');
    if (mode === 'onlyIf' && !take('才')) expected('“只有”应接“才”。“只要…就…”说的是反方向。');
    outcome = readOutcome();
  }
  take('。');
  space();
  if (pos < text.length) fail('一次只读一句话，请移去句末多出的文字。', pos, text.trimEnd().length);
  const claim = {mode, conditions, outcome};
  if (choice) claim.choice = true;
  return claim;
}

/** Normalize punctuation and spacing outside the quotes only. */
export function formatClaim(claim) {
  const {mode, conditions, outcome, choice = false} = claim ?? {};
  if (!['if', 'onlyIf', 'iff'].includes(mode)) fail('请选择“只要…就…”“只有…才…”或“当且仅当”。');
  if (typeof choice !== 'boolean') fail('请明确是否使用“能选”。');
  if (!Array.isArray(conditions) || !conditions.length) fail('请至少写一个条件。');
  const seen = new Set();
  for (const value of conditions) checkLabel(value, '条件', seen);
  checkLabel(outcome, choice ? '行动' : '结果');
  const terms = `「${conditions.join('」且「')}」`;
  const result = `${choice ? '能选' : ''}「${outcome}」`;
  if (mode === 'if') return `只要${terms}，就${result}。`;
  if (mode === 'onlyIf') return `只有${terms}，才${result}。`;
  return `${result}当且仅当${terms}。`;
}
