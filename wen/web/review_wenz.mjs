// The caller supplies replayConsent's snapshot and the table-support bit.
// Ignore ready. The kernel must reduce a proposition or its negation for
// each case, including when another condition still blocks permission.
const seats = ['甲', '乙', '丙'];

function checkSeats(group) {
  if (!Array.isArray(group) || seats.filter(s => group.includes(s)).length !== group.length) {
    throw new TypeError('请核对甲、乙、丙的席位，每组内每席只列一次。');
  }
}

function flag(name, value) {
  return `(出 用 透 ${name} (理) () : 然否 := ${value ? '真然' : '假然'})`;
}

function prove(name, claim, holds) {
  const judgment = holds ? `${claim} := 真立` : `(非 ${claim}) := (函 ([据 : ${claim}]) 据)`;
  return `(出 律 藏 ${name} (理) () : ${judgment})`;
}

export function reviewWenz({active, paused, quorum, executed}, supported) {
  checkSeats(active);
  checkSeats(paused);
  if (!Number.isInteger(quorum) || quorum < 1 || quorum > seats.length) {
    throw new TypeError('门槛须为一到三席。');
  }
  if (typeof supported !== 'boolean' || typeof executed !== 'object' || Array.isArray(executed)) {
    throw new TypeError('请核对原句是否得到现表支持、清单是否已生成。');
  }
  const enough = active.length >= quorum;
  const lines = [
    '; 给定以下输入，本轮规则是否许可生成清单？判定带「非」表示该项不成立。',
    '; 原句的表内支持和各席状态由程序给出，须另核对原表和事件。这里不授权、不执行。',
    '; 未计文件容量、编辑或读取中的限制，也不核实身份和现实权限。',
    '(子 清单规则',
    flag('现表支持', supported),
    flag('已生成', executed !== null),
    ...seats.map(s => flag(s + '同意', active.includes(s))),
    ...seats.map(s => flag(s + '暂缓', paused.includes(s))),
    `(出 用 透 门槛 (理) () : 数 := ${'(数继 '.repeat(quorum)}数零${')'.repeat(quorum)})`,
    '',
    '; 数逾然 门槛 票数 即门槛不超过票数。暂缓不撤票。',
    '(出 用 透 票数 (理) () : 数 := (数加 (真计 甲同意) (数加 (真计 乙同意) (真计 丙同意))))',
    '(出 用 透 足票 (理) () : 然否 := (数逾然 门槛 票数))',
    prove('足票判定', '(然真 足票)', enough),
    '(出 用 透 规则许可 (理) ([有暂缓 : 然否]) : 理境 :=',
    '  (然真 (然合 现表支持 (然合 (然反 已生成) (然合 足票 (然反 有暂缓))))))',
    '',
    '; 以下各次都从当下出发，只假设指定的一席解除自己的暂缓。',
  ];
  for (const lift of [null, ...paused]) {
    const name = lift ? '仅解' + lift : '当下';
    if (lift) lines.push(prove(lift + '确有暂缓', `(然真 ${lift}暂缓)`, true));
    const [a, b, c] = seats.map(s => s === lift ? '假然' : s + '暂缓');
    const held = paused.some(s => s !== lift);
    lines.push(
      `(出 用 透 ${name}有暂缓 (理) () : 然否 := (然或 ${a} (然或 ${b} ${c})))`,
      prove(name + '暂缓判定', `(然真 ${name}有暂缓)`, held),
      prove(name + '判定', `(规则许可 ${name}有暂缓)`, supported && executed === null && enough && !held),
      '',
    );
  }
  return [...lines, ')', ''].join('\n');
}
