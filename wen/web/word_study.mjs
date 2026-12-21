import {buildForm,compare,enact,halls,oldReadings,reads,revisions,showForm,showMoves,stages} from './word_form.mjs';
import {extraQuestions} from './word_basis.mjs';
import {actions,answers,probeName,questions,wordChecks,wordWenz} from './word_wenz.mjs';

export const scope = lab => ['','','二','三','四'][lab.limit] + '格' + ['末读','双读','可删'][lab.stage];
export const term = (lab,id) => scope(lab) + lab.labels[id];
export const naming = lab => [
  '“末东”指末项是东馆。空表单独取名。',
  '“首序”记接下来会读到的首项。先读一次，再每追加一次东馆就读一次，合计读 ' + lab.limit +
    ' 次。它记的是读数，不能当作填写记录。空表单独取名。',
  '“倒读”从末项往回读，每读一次就删去末项，读到空表为止。空表单独取名。'
][lab.stage];
export function scopeGuard(lab,name) {
  const zero = term(lab,lab.learned.of[0]);
  return '(出 律 藏 ' + name + ' (理) () : ((@ 同 1) 词态 起点 ' + zero + ') := ((@ 同反 1) 词态 ' + zero + '))';
}

export const action = (lab,i) => lab.actions[i] ?? '不动';
export const caption = (lab,kind,i) => kind === 'state' ? showForm(lab.states[i]) : action(lab,i);
export const explainProbe = q => (q.actions.length ? showMoves(q.actions) + '，再' : '直接') + reads[q.question];

export function study(limit,stage) {
  const now = buildForm(limit,stage);
  const old = stage ? buildForm(limit,stage-1) : null;
  const oldOf = old?.learned.of ?? now.states.map(()=>0);
  const {total,questions:probes} = extraQuestions(now.machine,oldOf);
  const changes = old ? revisions(old,now) : null;
  const signatures = now.states.map((_,s)=>[oldOf[s],...probes.map(p=>p.values[s])].join(','));
  for (let s = 0; s < signatures.length; s++) for (let i = 0; i < s; i++) {
    if ((signatures[i] === signatures[s]) !== (now.learned.of[i] === now.learned.of[s])) {
      throw new Error('旧名与补问还不能精确还原新名。');
    }
  }
  return {old,now,total,probes,changes};
}

export function comparePair({old,now},kind,i,j) {
  const state = kind === 'state';
  const test = compare(now,kind,i,j);
  const rows = test ? enact(now,kind,i,j,test) : [];
  const oldIndex = x => state ? x : x === now.actions.length ? old.actions.length : x;
  const added = old && !state && [i,j].some(x=>x >= old.actions.length && x < now.actions.length);
  const before = !old || added ? null : compare(old,kind,oldIndex(i),oldIndex(j));
  const previous = !old ? '' : '按同容量的“' + stages[old.stage] + '”，' + (added ?
    '其中有尚不允许的动作。' : before ? '已经要分开。' : '可以同名。');
  const same = state && oldReadings(now.states[i],now.states[j]).every(r=>r.values[0] === r.values[1]);
  const scopeNote = state && i !== j && same ?
    '发生过什么、首次和末次谁在前，这些原表上的旧问法全都同答。' : '';
  const sameStart = !state && test?.prefix.length && (() => {
    const fromBlank = a=>a === now.actions.length ? 0 : now.machine.step[0][a];
    return now.learned.of[fromBlank(i)] === now.learned.of[fromBlank(j)];
  })();
  const why = test ? (sameStart ? '从空表开始，任意接下去都看不出区别。' : '') +
    (test.prefix.length ? '先' + showMoves(test.prefix) + '，再分别用左、右两种填法。' : '') +
    (test.suffix.length ? '两边都' + showMoves(test.suffix) + '，再' : '直接') + reads[test.question] + '。' :
    (i === j ? '两边选的是同一个。' : state ? '此后无论做多少步，再问哪一项，两张表都同答。' :
      '从空表开始，放到任意容许的前后文里，两种填法都同答。');
  return {kind,i,j,test,rows,previous,scopeNote,why};
}

// Replay a discriminating context in a separate native unit. Start at the
// actual empty form, without copying the learned ID for either side.
export function contextSource({now},pair) {
  const {i,j,kind,test} = pair;
  if (!test) return null;
  const apply = path => path.reduce((s,a)=>'(' + actions[a] + ' ' + s + ')','起点');
  const lines = ['(子 重走一遍',scopeGuard(now,'核对照起点')];
  for (const [k,id] of [i,j].entries()) {
    const input = kind === 'state' ? now.states[id].map(v=>v-1) : id === now.actions.length ? [] : [id];
    const start = apply([...test.prefix,...input,...test.suffix]);
    const result = '(' + questions[test.question] + ' ' + start + ')';
    const expected = answers[k ? test.right : test.left];
    lines.push('(出 律 藏 ' + (k ? '核乙' : '核甲') + ' (理) () : ((@ 同 1) 读值 ' + result + ' ' + expected +
      ') := ((@ 同反 1) 读值 ' + expected + '))');
  }
  return lines.join('\n') + ')\n';
}

export function sources({now,probes}) {
  const args = [now.machine,now.learned,probes,now.labels.map((_,i)=>term(now,i))];
  return {terms:wordWenz(...args),checks:wordChecks(...args)};
}

export function report(lesson,pair) {
  const {old,now,changes,total,probes} = lesson;
  const {kind,i,j,why,previous,scopeNote,rows,test} = pair;
  const lines = ['一个词，什么时候要分开？',scope(now) + '　' + stages[now.stage],
    '最多留最近 ' + now.limit + ' 项。满后追加会挤掉最早一项。只填会替换整张表。空表有独立读数。',
    (now.stage === 2 ? '删末项不会找回先前被挤掉的内容，删空表仍为空。' : ''),
    '动作　' + now.actions.join('、'), '问题　' + now.questions.join('、'),
    '\n甲　' + caption(now,kind,i),'乙　' + caption(now,kind,j),previous,scopeNote,why];
  if (test) for (const [k,r] of rows.entries()) lines.push((k ? '乙' : '甲') + '　' +
    showForm(r.start) + (test.suffix.length ? '　接着得到 ' + showForm(r.end) : '') + '　答' + halls[r.value]);
  lines.push('\n' + now.states.length + ' 张原表，当前至少需 ' + now.learned.classes.length + ' 个状态名。',
    naming(now),old ? '旧名的读法。' + naming(old) : '',
    '每个状态名承诺以后任走有限步、再问任一允许的问题都同答。动词还要放到每个可达的前文里试。',
    '可互换的动作按组列出。' + now.names.classes.map(g=>g.map(a=>action(now,a)).join(' / ')).join('　·　'),
    '\n' + (old ? '保留同容量的“' + stages[old.stage] + '”旧名' : '从零开始') + '，从 ' + total + ' 种不同答法中选出 ' +
    probes.length + ' 道补问。每道都从原表副本开始，统一预先选定，题数最少，平局再省动作。');
  for (const p of probes) {
    const [a,b] = p.witness;
    lines.push(probeName(p) + '　' + explainProbe(p) + '。本组少它就分不开 ' +
      showForm(now.states[a]) + ' 和 ' + showForm(now.states[b]) + '。');
  }
  if (changes) {
    lines.push('\n沿旧名查去向。分成多个新名处若只剩旧名，就须补证，不能擅选。');
    for (const [id,g] of changes.states.entries()) {
      lines.push(term(old,id) + ' → ' + g.into.map(x=>term(now,x)).join('、'));
    }
  }
  lines.push('\n按原表重算。每行列出原表、新名和依次补问的答案。');
  now.states.forEach((w,s)=>lines.push(showForm(w) + '　' + term(now,now.learned.of[s]) + '　' +
    probes.map(p=>halls[p.values[s]]).join('、')));
  lines.push('名字开头标明容量和用途。原表仍在时可从起点逐项追加重建。旧名没有保存的经历，不能靠改名恢复。');
  return lines.filter(Boolean).join('\n') + '\n';
}
