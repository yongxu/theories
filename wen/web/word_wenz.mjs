export const actions = Object.freeze(['追加东', '追加西', '只填东', '只填西', '清空', '撤掉末项']);
export const questions = Object.freeze(['读末', '读首']);
export const answers = Object.freeze(['空项', '东', '西']);
// Small machines without a surface vocabulary use local ordinal names.
function constructors(labels,count) {
  if (labels === undefined) return id => '词' + id;
  if (!Array.isArray(labels) || labels.length !== count || new Set(labels).size !== count ||
      [...labels].some(s=>typeof s !== 'string' || !/^[一-龥]{1,16}$/u.test(s))) {
    throw new Error('每类须有一个独立的中文名。');
  }
  return id => labels[id];
}

// Accept any partition that preserves the answers and commutes with every
// action. Using its first member is justified only after checking all members.
function check({step, read}, {classes, of}) {
  const n = step.length, a = step[0]?.length, q = read[0]?.length;
  if (![step, read, classes, of].every(Array.isArray) || n < 1 || n > 31 ||
      of.length !== n || read.length !== n || !(a >= 1 && a <= actions.length) ||
      !(q >= 1 && q <= questions.length)) {
    throw new RangeError('请给出 1 到 31 个状态，每个状态列出 1 到 6 个动作和 1 到 2 个读数。');
  }
  const seen = new Set();
  for (const [id, group] of classes.entries()) {
    if (!Array.isArray(group) || !group.length) throw new TypeError('每个词态都要有原状态。');
    for (const s of group) {
      if (!Number.isInteger(s) || s < 0 || s >= n || seen.has(s) || of[s] !== id) {
        throw new TypeError('每个原状态须恰好属于一个词态，且两份编号相符。');
      }
      seen.add(s);
    }
  }
  if (seen.size !== n) throw new TypeError('有原状态没有对应的词态。');
  for (const [s, id] of of.entries()) {
    const first = classes[id][0];
    if (!Array.isArray(step[s]) || step[s].length !== a || !Array.isArray(read[s]) || read[s].length !== q) {
      throw new TypeError('各行的动作数和读数个数须相同。');
    }
    for (const [i, t] of step[s].entries()) {
      if (!Number.isInteger(t) || t < 0 || t >= n || of[t] !== of[step[first][i]]) {
        throw new TypeError('同一词态做同一动作后，须落在同一词态。');
      }
    }
    for (const [i, v] of read[s].entries()) {
      if (!Number.isInteger(v) || v < 0 || v >= answers.length || v !== read[first][i]) {
        throw new TypeError('同一词态的同一读数须一致，且只能是空项、东或西。');
      }
    }
  }
}

function enumeration(type, names) {
  return [`(出 体 透 ${type} ${type}归 (理) () : (型 零)`,
    ...names.map(name => `  (构 ${name} () : ${type})`)].join('\n') + ')';
}

// A new question is a composition of the old primitives. Derive its
// spelling from the program rather than embedding an arbitrary source label.
export function probeName(probe) {
  return (probe.actions.length ? probe.actions.map(a=>actions[a]).join('再') + '后' : '原样') + questions[probe.question];
}

function expression(probe) {
  const form = probe.actions.reduce((s,a) => '(' + actions[a] + ' ' + s + ')','原');
  return '(' + questions[probe.question] + ' ' + form + ')';
}

function aliases({step},{of}) {
  return [0,1].filter(a => step[0].length > a+2 && step.every(row => of[row[a]] === of[row[a+2]]));
}

export function wordWenz(machine, learned, probes = [], labels) {
  check(machine, learned);
  const word = constructors(labels,learned.classes.length);
  const {step, read} = machine, {classes, of} = learned;
  function operation(name, type, result) {
    return [`(出 用 透 ${name} (理) ([原 : 词态]) : ${type} :=`,
      `  (析 原 : (函 ([_ : 词态]) ${type})`,
      ...classes.map(([s], id) => `    [${word(id)} () => ${result(s)}]`)].join('\n') + '))';
  }
  const shorthand = aliases(machine, learned).map(a =>
    '(出 用 透 填' + answers[a+1] + ' (理) ([原 : 词态]) : 词态 := (' + actions[a] + ' 原))');
  return ['(子 词的用法',
    enumeration('词态', classes.map((_, id) => word(id))),
    enumeration('读值', answers),
    `(出 用 透 起点 (理) () : 词态 := ${word(of[0])})`,
    ...step[0].map((_, a) => operation(actions[a], '词态', s => word(of[step[s][a]]))),
    ...read[0].map((_, q) => operation(questions[q], '读值', s => answers[read[s][q]])),
    ...shorthand,
    ...probes.map(p => '(出 用 透 ' + probeName(p) + ' (理) ([原 : 词态]) : 读值 := ' + expression(p) + ')'),
    ')', ''].join('\n');
}

// Load this second unit after wordWenz. Its targets come directly from each
// original row, including rows not used as representatives in the first unit.
export function wordChecks(machine, learned, probes = [], labels) {
  check(machine, learned);
  const word = constructors(labels,learned.classes.length);
  const {step, read} = machine, {of} = learned;
  const lines = ['(子 逐态核对'];
  const shorthand = aliases(machine, learned);
  function equality(name, type, term, expected) {
    lines.push(`(出 律 藏 核${name} (理) () : ((@ 同 1) ${type} ${term} ${expected}) := ((@ 同反 1) ${type} ${expected}))`);
  }
  equality('起点', '词态', '起点', word(of[0]));
  for (const [s, id] of of.entries()) {
    for (const [a, t] of step[s].entries()) {
      equality(s + actions[a], '词态', `(${actions[a]} ${word(id)})`, word(of[t]));
    }
    for (const a of shorthand) {
      const alias = '填' + answers[a+1];
      equality(s + alias, '词态', '(' + alias + ' ' + word(id) + ')', word(of[step[s][a+2]]));
    }
    for (const [q, v] of read[s].entries()) {
      equality(s + questions[q], '读值', `(${questions[q]} ${word(id)})`, answers[v]);
    }
    for (const p of probes) {
      equality(s + probeName(p), '读值', '(' + probeName(p) + ' ' + word(id) + ')', answers[p.values[s]]);
    }
  }
  return [...lines, ')', ''].join('\n');
}
