// A handoff contains the sentence and the reader's interpretation, never a
// resolved rule or a verdict. Resolve names again against the current table.
import {parseClaim} from './claim_parse.mjs';
import {checkRule} from './claim_logic.mjs';
import * as reading from './reading.mjs';
import * as response from './response.mjs';

const fields = ['schema', 'bundle', 'sentence', 'meaning'];

// Localize the shared validators without catching parseClaim's source ranges.
function checked(operation) {
  try {
    return operation();
  } catch (error) {
    if (error instanceof SyntaxError) throw new SyntaxError('交接文件不是有效的 JSON。', {cause: error});
    if (error instanceof RangeError) throw new TypeError('交接文件嵌套过深。', {cause: error});
    if (error.message === 'Invalid duplicate JSON key') throw new TypeError('交接文件含重复的 JSON 字段。');
    if (error.message === 'Invalid file size (1 MiB)') throw new TypeError('交接文件不能超过 1 MiB。');
    if (error.message.startsWith('Invalid ')) {
      throw new TypeError(`请核对交接字段 ${error.message.slice(8)} 的格式。`, {cause: error});
    }
    throw error;
  }
}

function unique(items, label, role) {
  const matches = items.filter(item => item.label === label);
  if (!matches.length) throw new TypeError(`现表没有名为「${label}」的${role}，请逐字核对。`);
  if (matches.length > 1) {
    const ids = matches.map(item => item.id).join('、');
    throw new TypeError(`${role}「${label}」重名（${ids}），请在表里区分后再改原句。`);
  }
  return matches[0].id;
}

function validate(record) {
  if (!record || typeof record !== 'object' || Array.isArray(record)
      || Reflect.ownKeys(record).length !== fields.length
      || !fields.every(key => Object.hasOwn(record, key))) {
    throw new TypeError('交接文件须且只能含 schema、bundle、sentence、meaning 四个字段。');
  }
  const {schema, bundle, sentence, meaning} = record;
  if (schema !== 'wen-claim-v1') throw new TypeError('交接文件版本须为 wen-claim-v1。');
  if (bundle?.schema !== reading.schema && bundle?.schema !== response.schema) {
    throw new TypeError('请附上 dao-reading-v1 真假表或 dao-response-v1 行动表。');
  }
  const engine = bundle.schema === reading.schema ? reading : response;
  checked(() => engine.serializeBundle(bundle));
  const {mode, conditions, outcome, choice} = parseClaim(sentence);
  const table = bundle.current;
  const columns = conditions.map(label => unique(table.columns, label, '条件列'));
  let action = null;
  if (engine === reading) {
    if (choice) throw new TypeError('“能选”用于行动表。真假表请直接写要核对的结果。');
    if (meaning !== outcome) {
      throw new TypeError(`请把答案为“是”时的含义写成与结果「${outcome}」逐字相同的短语，或修订原句。`);
    }
  } else {
    const selected = table.actions.find(item => item.id === meaning);
    if (!selected) throw new TypeError('请用现表中已有的行动编号填写 meaning。');
    action = unique(table.actions, outcome, '行动');
    if (action !== meaning) {
      throw new TypeError(`原句结果「${outcome}」与所选行动「${selected.label}」不同，请核对。`);
    }
  }
  // On disk, repeat the context in which the answer was interpreted.
  // This catches accidental edits to the table. It does not authenticate
  // a reader, or prevent a writer from explicitly changing both copies.
  const {question, observer, scope} = table;
  const binding = {question, observer, scope, columns, action};
  const text = checked(() => reading.serializeJson({schema, bundle, sentence, meaning, binding}));
  return {text, binding, rule: {mode, columns, action}};
}

export function resolveClaim(record) {
  return validate(record).rule;
}

export function serializeClaim(record) {
  return validate(record).text;
}

export function parseClaimRecord(text) {
  if (typeof text !== 'string') throw new TypeError('请传入交接文件的 JSON 文本。');
  const wire = checked(() => reading.parseJson(text));
  if (!wire || !Object.hasOwn(wire, 'binding')) throw new TypeError('交接文件缺少确认时的问句和用词。');
  const {binding, ...record} = wire;
  const expected = validate(record).binding;
  const columns = binding?.columns;
  if (!binding || Object.keys(binding).length !== Object.keys(expected).length
      || ['question', 'observer', 'scope', 'action'].some(k => binding[k] !== expected[k])
      || !Array.isArray(columns) || columns.length !== expected.columns.length
      || columns.some((id, i) => id !== expected.columns[i])) {
    throw new TypeError('问句、观察者、范围或所用列与确认时不同。请重新核对含义，再导出。');
  }
  return record;
}

// A complete Boolean projection is stricter than evaluating a partial
// implication. Keep the original order, including any repeated readings.
export function projectClaim(table, rule) {
  checked(() => checkRule(table, rule));
  const {mode, columns, action} = rule;
  const labels = new Map(table.columns.map(c => [c.id, `条件「${c.label}」（${c.id}）`]));
  const outcomeLabel = action === null ? '答案（answer）'
    : `行动「${table.actions.find(a => a.id === action).label}」（${action}）`;
  const rows = table.rows.map(row => {
    function requireBool(value, label) {
      if (typeof value !== 'boolean') {
        throw new TypeError(`请先补全「${row.label}」（${row.id}）的${label}。`);
      }
      return value;
    }
    const conditions = columns.map(id => requireBool(row.values[id], labels.get(id)));
    const outcome = requireBool(action === null ? row.answer : row.ok[action], outcomeLabel);
    return {id: row.id, conditions, outcome};
  });
  return {mode, rows};
}
