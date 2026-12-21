import {planInquiry, tryFirst} from './inquiry_plan.mjs';
import {compareMistakes, replayInquiry} from './inquiry_replay.mjs';
import {inquiryNote} from './inquiry_note.mjs';
import {itemLabel} from './reading_edits.mjs';

const truth = value => value ? '是' : '否';
const names = (ids, label) => ids.map(label).join('、') || '无';
const reasons = {
  wrong: '判错', unknown: '材料待补', changed: '问法或用词变了',
  unavailable: '消息不再可用', unseen: '原表没见过这组读数',
};

// Only the simulated path changes. A real edit rebuilds it from the table.
// Parameters and answers here never become observations or travel in a claim.
export function inquiryPanel(host, record, excluded, {el, button, focus, download, nameMethod}) {
  const {before, current: table} = record.bundle;
  const column = id => '「' + itemLabel(table.columns, id) + '」';
  const label = id => '「' + itemLabel(table.rows, id) + '」';
  const visit = (id, key) => button(label(id), () => focus(id, key), 'link');
  const hidden = table.columns.filter(c => !table.visible.includes(c.id));
  const permitted = hidden.filter(c => !excluded.has(c.id)).map(c => c.id);
  const plan = planInquiry(table, permitted);
  const head = el('div', 'ask-head', el('h2', '', '怎样知道「' + record.meaning + '」？'),
    el('p', '', table.scope),
    el('p', '', '假如眼前是表里的某一种情形，你不知道是哪一行。每次只问一项，只答是或否。要逐件判对，最多得问几次？'));
  const choices = el('fieldset', 'ask-options', el('legend', '', '假如还可以问这些事'));
  for (const {id} of hidden) {
    const box = el('input');
    box.type = 'checkbox';
    box.checked = !excluded.has(id);
    box.value = id;
    box.onchange = () => {
      if (box.checked) excluded.delete(id);
      else excluded.add(id);
      inquiryPanel(host, record, excluded, {el, button, focus, download, nameMethod});
      host.querySelector('input[value="' + id + '"]').focus({preventScroll: true});
    };
    choices.append(el('label', 'builder-pick', box, itemLabel(table.columns, id)));
  }
  const known = el('p', '', plan.visible.length ? '已知' + names(plan.visible, column) + '的读数，不计问数。' : '暂时没有可直接用的已知消息。');
  const scope = el('div', 'ask-scope', known);
  if (hidden.length) scope.append(choices);
  if (table.columns.some(c => c.label === record.meaning && (plan.allowed.includes(c.id) || plan.visible.includes(c.id)))) {
    scope.append(el('p', 'wrong', '有一项和结果同名。能独立查到这条消息吗？若只是照抄结果，请取消这项再试。'));
  }
  if (plan.skipped.length) {
    const {column: first, id} = plan.skipped[0];
    scope.append(el('p', '', '只用逐行填全的列。暂略去' + names(plan.skipped.map(g => g.column), column) + '。'),
      button('核对' + label(id) + '的' + column(first), () => focus(id, first), 'link'));
  }
  const outcome = el('div', 'ask-outcome');
  outcome.setAttribute('aria-live', 'polite');
  const compare = el('div', 'ask-grid', scope, outcome);
  const notes = el('small', 'ask-note', '用全表找判别结果的方法，原句是否成立要另外核对。假定回答准确，提问不改变处境。请另查消息是否独立可得、谁有权问、能否及时答复。「留作原表」和「导出单句」都不保留这里的勾选和试答。');
  host.replaceChildren(head, compare);
  if (plan.kind === 'pending') {
    outcome.append(el('h2', '', '还要补材料'),
      el('p', '', visit(plan.id, plan.column), '的' + (plan.column ? column(plan.column) : '结果') +
        (plan.column ? '还没填。只用填全的列无法逐行判对。这里没试遍空格的填法，补齐后也可能无解。' : '还没填，先核对这件事的实际结果。')));
  } else if (plan.kind === 'blocked') {
    const [yes, no] = plan.witness;
    outcome.append(el('h2', 'wrong', '问完也分不清'),
      el('p', '', visit(yes), '的结果是“是”，', visit(no), '的结果是“否”。两件事在已见和允许追问的各项上完全相同。换个顺序也分不开。'));
    const a = table.rows.find(r => r.id === yes), b = table.rows.find(r => r.id === no);
    const more = hidden.filter(({id}) => excluded.has(id) && a.values[id] !== null &&
      b.values[id] !== null && a.values[id] !== b.values[id]);
    if (more.length) outcome.append(el('p', '', '若能问' + column(more[0].id) + '，至少可以分开这两件事。可以勾上再查全表。'));
    else outcome.append(el('p', '', '还有什么消息，在这两件事上会得到不同的回答？'));
  } else {
    const {fixed, perGroup, depth} = plan;
    const stats = el('div', 'ask-metrics');
    for (const [title, n] of [['事先列好', fixed.columns.length], ['看过再列', perGroup], ['按回答追问', depth]]) {
      stats.append(el('div', '', el('span', '', title), el('strong', '', String(n)), ' 问'));
    }
    outcome.append(stats, el('p', '', depth === 0 ? (plan.groups.length === 1 ? '所有结果都一样，无需提问。' : '仅凭已见的消息就够了，无需追加问题。')
      : depth < perGroup ? '看过已有消息再定清单，最坏仍需 ' + perGroup + ' 问。听完回答再选下一问，还能省 ' + (perGroup - depth) + ' 问。'
        : perGroup < fixed.columns.length ? '只要先看已有消息再列清单，就能省下这几问。根据新答复改问，最坏次数没有再降。'
          : '这张表上，根据新答复改问也不能减少最坏情况下的问数。'));
    const why = el('details', 'ask-why', el('summary', '', '三种问数怎样算？'));
    why.append(el('p', '', '先在所有能逐行判对的统一清单里找最短的一份，再按已见记录分组，各组重选清单，取最长的问数。最后逐组试遍能分开情形的第一问，算上答是、答否两边各自还要的最少次数，按更长的一边选问法。三次都只数追加的问题。'));
    if (fixed.columns.length) {
      why.append(el('p', '', '一份最短的统一清单有' + names(fixed.columns, column) + '。只从这份清单删一项，下面两件事就会同答，结果却相反。'));
      for (const {column: id, witness: [a, b]} of fixed.essential) {
        why.append(el('div', 'cut', '去掉' + column(id) + '，', visit(a), '和', visit(b), '就分不清。'));
      }
    }
    outcome.append(why);
    const walk = el('div', 'ask-walk');
    host.append(walk);
    walkTree(walk, plan, {el, button, column, visit});
    walk.append(button('下载推荐问法（不含试改）', () => download(inquiryNote(record, plan) + '\n', 'text/plain;charset=utf-8', '追问.txt'), 'link'));
    nameMethod(walk, permitted);
  }
  if (JSON.stringify(before) !== JSON.stringify(table)) {
    const previous = planInquiry(before);
    if (previous.kind === 'plan') {
      const trace = replayInquiry(before, table, previous, permitted);
      const missed = trace.filter(r => r.status !== 'correct');
      const {notes: mistakes, counterexamples} = compareMistakes(record, trace);
      const count = mistakes.size;
      const failures = [];
      if (count) failures.push('判错 ' + count + ' 件');
      if (missed.length > count) failures.push((missed.length - count) + ' 件无法核对');
      const text = '用原表填全的列重算一种问法，放到现表，' +
        (failures.length ? failures.join('，') : trace.length + ' 件都判对了');
      const old = el('details', 'ask-replay', el('summary', count ? 'wrong' : '', text),
        el('p', '', '从原表填全的列里重算，按现在勾选的范围逐件试。假定两表中“是”仍指同一件事。实际曾用哪一种问法，要对照当时留下的记录。'));
      if (count) {
        old.append(el('p', '', '对照“' + record.sentence + '”这句话，表中有 ' + counterexamples.length +
          ' 件反例。旧问法判错的 ' + count + ' 件里，有 ' +
          counterexamples.filter(id => mistakes.has(id)).length + ' 件也是反例。'));
      }
      const priorName = id => '「' + itemLabel(before.columns, id) + '」';
      if (!previous.depth) old.append(el('p', '', '原来的问法无需追加问题。'));
      const examples = missed.length ? missed : trace.slice(0, 1);
      for (const {id, status, output, steps} of examples) {
        const path = steps.map(s => priorName(s.column) + '答' + truth(s.value)).join('，');
        const answer = status === 'wrong' ? '旧答“' + truth(output) + '”，实际为“' + truth(!output) + '”'
          : status === 'correct' ? '答对了' : reasons[status];
        old.append(el('div', 'cut', visit(id), '　' + (path ? path + '。' : '') + answer + '。' + (mistakes.get(id) ?? '')));
      }
      host.append(old);
    }
  }
  host.append(notes);
}

function walkTree(host, plan, {el, button, column, visit}) {
  const {groups, allowed} = plan;
  const choose = el('select');
  choose.setAttribute('aria-label', '选一组已见记录');
  for (const {seen} of groups) {
    const label = seen.map((v, i) => column(plan.visible[i]) + '为' + truth(v)).join('，');
    choose.append(new Option(label || '没有预先可见的消息'));
  }
  choose.selectedIndex = groups.findIndex(g => g.depth === plan.depth);
  const label = el('div', 'bar', el('h2', '', '试着走一遍'));
  const walk = el('div', 'path');
  if (groups.length > 1) label.append(choose);
  else if (plan.visible.length) label.append(el('p', '', '只试这一组。' + choose.value + '。'));
  const note = el('p');
  host.append(label, note);
  if (plan.visible.length) host.append(el('small', '', '找不到相符的已见记录，先停在未定。'));
  host.append(walk);
  const steps = [];
  function restart() {
    steps.length = 0;
    const group = groups[choose.selectedIndex];
    note.textContent = (groups.length > 1 ? '在这组已见记录下，' : '') +
      (group.columns.length ? '若事先列好，可以问' + names(group.columns, column) + '。可以换个顺序，看问数会不会变。' : '不用再问。');
    draw(group.root, group.rows, allowed, group.depth);
  }
  choose.onchange = restart;
  function draw(node, rows, ids, depth, moveFocus = false, picked = node.column) {
    walk.replaceChildren();
    for (const [i, turn] of steps.entries()) {
      const back = button('改答', () => {
        steps.splice(i);
        draw(turn.node, turn.rows, turn.ids, turn.depth, true, turn.picked);
      }, 'link');
      walk.append(el('div', 'bar prior', '第 ' + (i + 1) + ' 问　' + column(turn.picked) + '　' + truth(turn.value), back));
    }
    if (Object.hasOwn(node, 'answer')) {
      const conclusion = el('h2', 'correct', '按表应答“' + truth(node.answer) + '”');
      conclusion.tabIndex = -1;
      walk.append(conclusion, el('p', '', '走了 ' + steps.length + ' 问。余下 ' + rows.length + ' 件的结果都一样。'));
      const list = el('details', '', el('summary', '', '看这条路对应的情形'));
      for (const row of rows) list.append(visit(row.id));
      walk.append(list);
      if (steps.length) walk.append(button('从头再试', restart));
      if (moveFocus) conclusion.focus({preventScroll: true});
      return;
    }
    let next = node;
    const question = el('select');
    const n = steps.length + 1;
    question.setAttribute('aria-label', '第 ' + n + ' 问');
    for (const id of ids) question.append(new Option(column(id), id));
    question.value = picked;
    const hint = el('p', 'ask-hint');
    hint.setAttribute('aria-live', 'polite');
    function respond(value) {
      const picked = question.value;
      steps.push({picked, value, node, rows, ids, depth});
      const subset = rows.filter(r => r.values[picked] === value);
      const rest = ids.filter(id => id !== picked);
      draw(next[value ? 'yes' : 'no'], subset, rest, remaining(next[value ? 'yes' : 'no']), true);
    }
    const yes = button('答是', () => respond(true), 'primary');
    const no = button('答否', () => respond(false));
    function explain() {
      const id = question.value;
      next = id === node.column ? node : tryFirst(rows, ids, id);
      const cost = id === node.column ? depth : next.depth;
      yes.disabled = !next.yes;
      no.disabled = !next.no;
      hint.textContent = (cost === depth ? '算上这一问，从这里最多还需 ' + cost + ' 问。'
        : '这样问，算上这一问最多还需 ' + cost + ' 问。改问' + column(node.column) + '，最多只需 ' + depth + ' 问。') +
        (yes.disabled || no.disabled ? '现有情形对这项都答' + (yes.disabled ? '否' : '是') + '。' : '');
    }
    question.onchange = explain;
    explain();
    walk.append(el('div', 'bar ask-turn', '第 ' + n + ' 问', question, el('div', 'tools', yes, no)), hint);
    if (moveFocus) question.focus({preventScroll: true});
  }
  function remaining(node) {
    return Object.hasOwn(node, 'answer') ? 0 : 1 + Math.max(remaining(node.yes), remaining(node.no));
  }
  restart();
}
