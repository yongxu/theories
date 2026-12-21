import {choiceKind} from './choice_order.mjs';

function selection(kind) {
  if (kind === 'rule') return '表内有保证';
  if (kind === 'blocked') return '表内没有兼顾所有情形的选法';
  return '能否兼顾所有情形还待核对';
}

// Only the time inequality in TimelyObservation.TimelyOK, with one deadline
// and one duration for every action. The two views supply the choices.
export function timingNote(views, {left, wait, act}) {
  const fields = [['剩余时间', left], ['等消息的时间', wait], ['行动耗时', act]];
  for (const [name, value] of fields) {
    if (value !== '' && (typeof value !== 'string' || /[^0-9]/u.test(value) || Number(value) > 1_000_000)) {
      return `${name}请填 0 到 1000000 的整数分钟，只写数字。`;
    }
  }
  const missing = fields.filter(([, value]) => value === '').map(([name]) => name);
  if (missing.length) return `请补上${missing.join('、')}，再看能等多久。`;

  const limit = Number(left) - Number(act);
  if (limit < 0) return `按所填时间，即使不等消息也会超时 ${-limit} 分钟。`;
  const delay = Number(wait);
  const after = delay > limit ? `等到消息再行动会超时 ${delay - limit} 分钟`
    : `等到消息再行动，时间${delay === limit ? '刚好' : '够用'}，${selection(choiceKind(views.early))}`;
  return `按所填时间，最多能等 ${limit} 分钟。${after}。不等消息，${selection(choiceKind(views.late))}。`;
}
