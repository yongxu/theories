import {citationState, readingCopy} from './citation_copy.mjs';

const $ = id => document.getElementById(id);
const labels = {same: '起始行未变', moved: '起始行有变', changed: '声明头有变'};
const node = (tag, text) => {
  const el = document.createElement(tag);
  el.textContent = text;
  return el;
};

function compare(item) {
  const {before: a, after: b} = item;
  const changed = a.header !== b.header;
  const headers = $('headers');
  headers.replaceChildren();
  if (!changed) {
    headers.append(node('small', '两版声明头文字相同'), node('pre', b.header));
    return;
  }
  const first = a.header.split('\n'), second = b.header.split('\n');
  let prefix = 0;
  while (prefix < Math.min(first.length, second.length) && first[prefix] === second[prefix]) prefix++;
  for (const [title, lines] of [['旧版', first], ['新版', second]]) {
    const code = node('pre', lines.slice(0, prefix).join('\n') + (prefix ? '\n' : ''));
    if (lines === first) code.className = 'before';
    code.append(node('mark', lines.slice(prefix).join('\n')));
    headers.append(node('small', title + ' · 从第一个不同的行开始标色'), code);
  }
}

function start(data) {
  const {before, after, doc, items} = data;
  const selected = new Set();
  const ids = items.map((_, i) => i);
  let visible, current;
  const param = new URLSearchParams(location.search);
  const initial = items.findIndex(r => r.line === Number(param.get('line') || '199')
    && (!param.has('column') || r.column === Number(param.get('column'))));
  const filtered = kind => ids.filter(i => !kind || citationState(items[i]) === kind);
  const moved = items.filter(r => r.before.line !== r.after.line).length;
  $('count').textContent = '《原问审计》的 ' + items.length + ' 处单行引文中，' + moved
    + ' 处起始行变了，其中 ' + filtered('changed').length + ' 处声明头也变了。';
  for (const [key, title] of Object.entries({'': '全部引文', changed: '声明头有变', moved: '只移行', same: '行号未变'})) {
    $('which').add(new Option(title + ' · ' + filtered(key).length, key));
  }

  function selection() {
    $('pick').checked = selected.has(current);
    $('clear').disabled = $('save').disabled = !selected.size;
    $('save').textContent = selected.size ? '下载摘录（' + selected.size + '）' : '下载摘录';
    for (const [index, id] of visible.entries()) {
      const item = items[id];
      const prefix = selected.has(id) ? '✓ ' : '';
      $('items').children[index].lastChild.textContent = prefix + item.label;
      $('small').options[index].text = prefix + item.line + ' · ' + item.label;
    }
  }

  function show(index) {
    current = index;
    const r = items[index], a = r.before, b = r.after;
    const state = citationState(r);
    $('position').textContent = '原文第 ' + r.line + ' 行 · 第 ' + r.column + ' 列';
    $('title').textContent = r.label;
    $('reason').textContent = '沿着旧版的行号找到原声明。新版中，文件路径和命名空间都变了。';
    if (b.name.endsWith('.ParamIndep.notEntails')) {
      $('reason').textContent = '如果同一处境允许换一种评价，而有一种评价不认同我们的取舍，就不能单凭这条规律推出那项取舍。';
    }
    for (const [key, rev, source] of [['was', before, a], ['now', after, b]]) {
      $(key).textContent = (key === 'was' ? '旧版' : '新版') + ' · ' + rev;
      $(key + 'Line').textContent = source.path.split('/').at(-1) + ' · ' + source.line;
      $(key + 'Path').textContent = source.name;
    }
    $('landed').textContent = r.landed.trim() || '（空行）';
    $('jumpTitle').textContent = '在新版仍查第 ' + a.line + ' 行，会读到什么？';
    $('jump').open = $('commands').open = false;
    $('verdict').className = state;
    $('verdict').textContent = state === 'same' ? '换了路径，起始行相同' : state === 'moved'
      ? '起始行变了，声明头文字相同' : '第四项变短了，还能推出旧句吗？';
    $('explain').textContent = state === 'changed'
      ? '直接代入时 Lean 拒绝了。加上原前提里已有的“锚点受保护”，可以在现行类型下恢复旧句。若保护区为空，“受保护的点都不会被写入”依然成立，锚点却没有得到保护。'
      : '两版全名不同。引用时要写清版本。文字相同也要看所用定义，才能判断含义有没有变。';
    compare(r);
    const see = (rev, file, line) => 'git show ' + rev + ':' + file + " | cat -n | sed -n '" + line + ',' + (line + 12) + "p'";
    const commands = [see(after, doc, r.line), see(before, a.path, a.line), see(after, b.path, b.line)];
    if (state === 'changed') commands.push('python3 -B wen/bridges/replay_audit_citations.py --lean');
    $('git').textContent = commands.join('\n\n');
    $('small').value = String(index);
    for (const [k, id] of visible.entries()) {
      const entry = $('items').children[k];
      entry.setAttribute('aria-current', String(id === index));
      if (id === index) {
        const box = $('items');
        const top = entry.getBoundingClientRect().top - box.getBoundingClientRect().top;
        if (top < 0 || top + entry.offsetHeight > box.clientHeight) {
          box.scrollTop += top - box.clientHeight / 3;
        }
      }
    }
    selection();
    history.replaceState(null, '', '?line=' + r.line + '&column=' + r.column);
  }

  function list() {
    visible = filtered($('which').value);
    $('items').replaceChildren();
    $('small').replaceChildren();
    for (const id of visible) {
      const r = items[id], state = citationState(r);
      const b = document.createElement('button');
      if (state === 'changed') b.className = 'special';
      b.append(node('small', '原文 ' + r.line + '　' + labels[state]), node('span', r.label));
      b.onclick = () => show(id);
      $('items').append(b);
      $('small').add(new Option(r.label, String(id)));
    }
    $('total').textContent = visible.length + ' 处';
    show(visible.includes(current) ? current : visible[0]);
  }

  $('which').onchange = list;
  $('small').onchange = () => show(Number($('small').value));
  $('pick').onchange = () => {
    if ($('pick').checked) selected.add(current);
    else selected.delete(current);
    selection();
  };
  $('clear').onclick = () => { selected.clear(); selection(); };
  $('save').onclick = () => {
    const text = readingCopy(data, [...selected]);
    const a = document.createElement('a');
    a.href = URL.createObjectURL(new Blob([text], {type: 'text/markdown;charset=utf-8'}));
    a.download = 'citations-' + after + '.md';
    a.click();
    setTimeout(() => URL.revokeObjectURL(a.href), 30000);
  };
  current = initial;
  $('reader').hidden = false;
  list();
}

try {
  const response = await fetch('./audit-citations.json');
  if (!response.ok) throw new Error('材料未载入');
  start(await response.json());
} catch {
  $('reader').hidden = true;
  $('count').textContent = '无法对照原件。请从仓库的本地服务打开。';
}
