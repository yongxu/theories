import {schema} from './reading.mjs';
import {audioClaim} from './method_example.mjs';
import {predictor} from './trace_exchange.mjs';

const east = '东馆', west = '西馆';
const forms = [[east,west,west,east], [west,east,east,west]];

export const readers = {direct:'直接读同名项', folded:'先转成 Map 再读'};

// No requests are sent. Both readers consume the very same ordered entries.
export function readForm(word,mode) {
  const params = new URLSearchParams(word.map(value => ['馆',value]));
  if (mode === 'direct') return params.get('馆') === east;
  if (mode === 'folded') return new Map(params).get('馆') === east;
  throw new TypeError('请选择一种读法。');
}

export function formExample(mode = null, probe = null) {
  if (Boolean(mode) !== Boolean(probe)) throw new TypeError('请同时给出读法和试填次序。');
  const words = structuredClone(forms);
  if (probe) words.push(probe.word.slice());
  const current = {
    question:'只要填过东馆，读出的就是东馆。', observer:'接收表单的人',
    scope:'“馆”可填多次。两馆都填过。' + (mode ? '本机' + readers[mode] + '。' : '本机的两种读法对这两份表单同答。'),
    columns:[{id:'east',label:'填过东馆'},{id:'west',label:'填过西馆'}],visible:[],
    rows:words.map((word,i) => {
      const answer = readForm(word,mode ?? 'direct');
      if (!mode && answer !== readForm(word,'folded')) throw new Error('两种读法在起点已经不同。');
      return {id:'form'+(i+1),label:'表单'+(i+1),answer,
        values:{east:word.includes(east),west:word.includes(west)}};
    }),
  };
  const before = mode ? formExample().claim.bundle.current : structuredClone(current);
  return {claim:{schema:'wen-claim-v1', sentence:'只要「填过东馆」，就「读出东馆」。',meaning:'读出东馆',
    bundle:{schema,before,current}}, words};
}

// Learn only from the two starting rows. Omit those rows and the selected
// experiment from the check. Unknown lookups stay unknown.
export function replayForms(mode,probe,atom) {
  const {claim,words} = formExample();
  const predict = predictor(claim.bundle.current,words,atom);
  const used = new Set([...words,probe.word].map(word => word.join('/')));
  const result = {right:0,wrong:0,unknown:0,firstError:null};
  for (let n = 2; n <= 6; n++) for (let i = 1; i < 2 ** n - 1; i++) {
    const word = Array.from({length:n},(_,j) => i & (1 << j) ? east : west);
    if (used.has(word.join('/'))) continue;
    // Both old readings are true on every word in this range.
    const vote = predict(0,word), answer = readForm(word,mode);
    if (!vote) result.unknown++;
    else if (vote.answer === answer) result.right++;
    else {
      result.wrong++;
      result.firstError ??= {word,expected:vote.answer,actual:answer};
    }
  }
  return result;
}

// Fabricated pre-outcome events. The sign is a deliberately misleading
// alternative. Neither sequence was measured in the original audio example.
export function studioExample(tenth = false) {
  const claim = audioClaim(2);
  const current = claim.bundle.current;
  const up = ['压下推杆','抬起推杆','压下推杆','抬起推杆'];
  const down = ['压下推杆','抬起推杆','抬起推杆','压下推杆'];
  const on = ['放下牌子','举起牌子','放下牌子','举起牌子'];
  const off = ['放下牌子','举起牌子','举起牌子','放下牌子'];
  const words = Array.from({length:8},() => [...up,...on]);
  words.push([...down,...off]);
  if (tenth) {
    claim.bundle.before = structuredClone(current);
    const row = audioClaim(4).bundle.current.rows.at(-1);
    const values = Object.fromEntries(current.columns.map(c => [c.id,row.values[c.id]]));
    current.rows.push({...row,values});
    words.push([...down,...on]);
  }
  return {claim,words};
}

// An actual local observation for each reader. Never append the expected
// answer in place of running the reader.
export function runReaders(probe,candidates) {
  return Object.entries(readers).map(([mode,label]) => {
    const sample = formExample(mode,probe);
    const answer = sample.claim.bundle.current.rows.at(-1).answer;
    const results = candidates.map(atom => replayForms(mode,probe,atom));
    return {mode,label,sample,answer,results};
  });
}
