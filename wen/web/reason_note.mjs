import {discover, shared} from './reason_discovery.mjs';
import {renameTree} from './reason_transfer.mjs';
import {factor} from './reason_factor.mjs';
import {sayForm, sayInput} from './reason_words.mjs';
import {quote} from './inquiry_note.mjs';
import {itemLabel} from './reading_edits.mjs';

export const truth = value => value === null ? '未填' : value ? '是' : '否';
export const labels = table => table.columns.map(c => itemLabel(table.columns, c.id));
const rowNames = (table, ids) => ids.map(id => quote(itemLabel(table.rows, id))).join('、');

export function finding(table, r) {
  if (r.conflict) return rowNames(table, r.conflict) + '读数相同，结果却相反。先查是否记错，或还漏了能分开它们的条件。';
  if (r.kind === 'empty') return '没有一行填齐读数与结果。请先补一行。';
  if (r.kind === 'limit') return '完整记录彼此相容，但在这次的写法和长度内，找不到解释。可以放宽长度或重看原先的假定。';
  if (r.probe) return sayInput(r.ids, r.probe.index, labels(table)) + '。结果会怎样？';
  return (r.missing ? '这个长度内只剩一种。还有组合待核对，可以找它会不会出错。' :
    r.assumption ? '连同这次假设，每种组合都有了答案。' : '每种组合都有完整记录，答法已经确定。') + '写成一句就是 ' + sayForm(r.fits[0].root, labels(table)) + '。';
}

export function skipped(table, r) {
  return r.ignored.length ? '未算入' + rowNames(table, r.ignored) +
    '。这些行缺项，也可能推翻结论。下文只据其余完整行推算。' : '';
}

export function examples(table, r) {
  return r.fits.slice(0, 12).map(f => {
    const prediction = r.probe ? ' · 试问答' + truth(Boolean(f.bits & (1 << r.probe.index))) : '';
    return f.cost + ' 次' + prediction + '　' + sayForm(f.root, labels(table));
  });
}

export function compare(source, target, r) {
  const from = discover(source);
  const lines = [];
  const stop = text => ({lines: [...lines, text], part: null});
  if (from.ignored.length) lines.push('原表' + skipped(source, from));
  if (from.conflict) lines.push('原表中' + finding(source, from));
  if (r.conflict) lines.push('新表有同读异答。');
  if (from.ignored.length || r.ignored.length) lines.push('请先补齐两表所有行，再核对整段。');
  if (lines.length) return stop('暂停借用。');
  if (from.missing) return stop('原表还缺 ' + from.missing + ' 种组合，暂不借用。');
  if (from.n > r.n) return stop('新表的条件更少，无法给原表每一项各找一项。');
  const matches = shared(source, target);
  if (!matches.length) return stop('在已有记录里，找不到覆盖原表每种组合且一一同答的接法。');
  const {mapping, fixed, outside} = matches[0];
  const a = labels(source), b = labels(target);
  const pairs = mapping.map((k,i) => quote(a[i]) + ' 对应 ' + quote(b[k]));
  const conditions = fixed.flatMap((v,j) => v === null ? [] : [quote(b[j]) + '为' + truth(v)]);
  const when = conditions.length ? '固定' + conditions.join('、') + '时' : '无需固定额外条件';
  lines.push('找到 ' + matches.length + ' 种接法' + (matches.length > 1 ? '，这里只展开第一种' : '') +
    '。' + when + '，原表 ' + (2 ** from.n) + ' 种组合在新表里都见过，逐一同答。', pairs.join('，') + '。');
  if (outside) lines.push('拿掉限制就会出错。' + sayInput(r.ids, outside.index, b) +
    '时，照搬会答' + truth(outside.expected) + '，记录却是' + truth(outside.observed) + '。');
  else if (conditions.length) lines.push('离开这个条件，没有据此确认其他组合。');
  if (!from.fits.length) return stop('原表能逐格核对，但在六次以内写不下。');
  const part = renameTree(from.fits[0].root, mapping);
  lines.push('把原表的判断换成这里的说法，得到 ' + sayForm(part, b) + '。');
  return {lines, part};
}

// The shorthand abbreviates the projected expression, never the entire target.
// Check it on all inputs, including those absent from the two records.
export function rewrites(table, r, part, name) {
  const label = quote(name.trim() || '同一段');
  if (!part) return name.trim() ? ['原表判断的暂名草稿为' + label + '。当前未展开共同段。'] : [];
  if (!r.fits.length) return ['把上式简称为' + label + '。本次限内没有解释可供改写。'];
  const lines = [];
  r.fits.slice(0, 12).forEach((f, i) => {
    const change = factor(r.n, part, f);
    if (!change) return;
    const link = change.op === 'and' ? '且' : '或';
    const extra = change.rest ? link + '（' + sayForm(change.rest, labels(table)) + '）' : '';
    lines.push('第 ' + (i + 1) + ' 种　' + label + extra);
  });
  return ['把上式简称为' + label + '。在列出的 ' + Math.min(12, r.fits.length) +
    ' 种解释中，有 ' + lines.length + ' 种能直接用它，或再用“且”“或”接上最多提两次条件的补充。' +
    '若补充本身已经等于整句，就不算借用。每次改写都与原解释在全部 ' + 2 ** r.n + ' 种组合上同答。完整行没给出答案的地方仍是预言。', ...lines];
}

export function note(source, target, budget, name, context) {
  const r = discover(target.bundle.current, budget);
  const t = target.bundle.current, s = source.bundle.current, b = labels(t);
  const {lines, part} = compare(s, t, r);
  const origin = (which, claim, table) => [which + '　' + quote(claim.sentence),
    '确认的问句　' + quote(table.question), '谁在问　' + quote(table.observer),
    '范围　' + quote(table.scope), '结果为是　' + quote(claim.meaning)];
  return ['从记录认理', ...origin('新单句', target, t), context, skipped(t,r),
    '这里解释结果列，不重新判定原句中的推断。每列取是或否。只用完整行，假定同一组合结果相同。条件可取反，用且或连接，恒真恒假记零次，重复照算。同答的写法合并。',
    ...(r.kind === 'empty' ? [] : ['不限长度有 ' + r.unrestricted + ' 种答法。条件至多出现 ' + r.budget +
      ' 次时有 ' + r.fits.length + ' 种，其中最短 ' + r.shortest.length + ' 种。']),
    finding(t,r), ...(r.probe ? ['按限内全部解释试问，答是留下 ' + r.probe.yesCount +
      ' 种，答否留下 ' + r.probe.noCount + ' 种。试答不写进材料。'] : []),
    ...(r.fits.length > 12 ? ['只列前 12 种。'] : []),
    ...examples(t,r).map((line,i) => (i+1) + '. ' + line),
    ...(r.unanimous.length ? ['完整行尚无答案，限内解释却全体同答。任意一处答反都足以推翻这组解释。'] : []),
    ...r.unanimous.map(({index,prediction}) => sayInput(r.ids,index,b) + '时，都答' + truth(prediction) + '。'),
    '\n换一件事', ...origin('原单句', source, s), ...lines, ...rewrites(t,r,part,name),
    '\n只核对原表整套答法能否在新表中逐格找到。找下一问时没有使用原表。请另核词义、可见性和实际能否试验。',
    '复核时请在“从记录认理”打开这两份真假表单句，选同一长度再算。正文只记下这次核对。']
    .filter(Boolean).join('\n') + '\n';
}
