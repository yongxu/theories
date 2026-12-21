import {parseClaimRecord, serializeClaim} from './claim_record.mjs';
import {planInquiry} from './inquiry_plan.mjs';
import {parseJson, serializeJson, schema as readingSchema} from './reading.mjs';

const schema = 'wen-method-v1';
const fields = ['schema', 'name', 'source', 'permitted', 'program', 'terms'];

function json(operation, value) {
  try {
    return operation(value);
  } catch (error) {
    if (error.message === 'Invalid file size (1 MiB)') throw new TypeError('问法文件不能超过 1 MiB。');
    if (error.message === 'Invalid duplicate JSON key') throw new TypeError('问法文件含重复的 JSON 字段。');
    if (error instanceof RangeError) throw new TypeError('问法文件嵌套过深。');
    if (error instanceof SyntaxError) throw new SyntaxError('问法文件不是有效的 JSON。', {cause: error});
    throw error;
  }
}

// Keep the recommendation, never the training rows attached to its leaves.
function branch(node) {
  if (Object.hasOwn(node, 'answer')) return {answer: node.answer};
  return {column: node.column, yes: branch(node.yes), no: branch(node.no)};
}

function build(name, record, permitted) {
  if (typeof name !== 'string' || !name.trim() || [...name].length > 500
      || /[\p{Cc}\u2028\u2029\uD800-\uDFFF]/u.test(name)) {
    throw new TypeError('请用 1 到 500 个字给问法取名，写在一行内。');
  }
  if (record?.bundle?.schema !== readingSchema) throw new TypeError('只能给真假表的追问办法取名。');
  // The validated claim wire makes an independent snapshot of both tables.
  const wire = JSON.parse(serializeClaim(record));
  const {binding, ...source} = wire;
  const table = source.bundle.current;
  if (permitted === undefined) permitted = table.columns.map(c => c.id).filter(id => !table.visible.includes(id));
  if (!Array.isArray(permitted) || permitted.length > table.columns.length
      || Reflect.ownKeys(permitted).length !== permitted.length + 1) {
    throw new TypeError('请列出允许追加的问题。');
  }
  permitted = [...permitted];
  const plan = planInquiry(table, permitted);
  if (plan.kind === 'blocked') {
    throw new TypeError(`即使问完也分不清 ${plan.witness.join(' 和 ')}，不能给这份问法取名。`);
  }
  if (plan.kind !== 'plan') throw new TypeError(`请先补全 ${plan.id} 的记录，再给问法取名。`);
  const program = {
    visible: plan.visible,
    groups: plan.groups.map(({seen, root}) => ({seen, root: branch(root)})),
  };
  // The sentence can omit a question used by the tree. Keep each source
  // column's wording separately so a one-sided edit cannot rename that step.
  const terms = table.columns.map(({id, label}) => ({id, label}));
  const method = {schema, name, source, permitted, program, terms};
  const text = json(serializeJson, {...method, source: wire});
  return {method, text};
}

// Follow the bounded, freshly computed program. Array order matters, object
// key order does not. Reject extra fields even if JSON would omit them.
function matches(actual, expected) {
  if (typeof expected !== 'object') return actual === expected;
  if (!actual || typeof actual !== 'object' || Array.isArray(actual) !== Array.isArray(expected)) return false;
  const keys = Reflect.ownKeys(expected);
  return Reflect.ownKeys(actual).length === keys.length &&
    keys.every(key => Object.hasOwn(actual, key) && matches(actual[key], expected[key]));
}

function verify(value, fromFile) {
  if (value?.schema !== schema || Array.isArray(value) || Reflect.ownKeys(value).length !== fields.length
      || !fields.every(key => Object.hasOwn(value, key)) || !Array.isArray(value.permitted)) {
    throw new TypeError('请核对 wen-method-v1 问法的版本和字段。');
  }
  const source = fromFile ? parseClaimRecord(json(serializeJson, value.source)) : value.source;
  const result = build(value.name, source, value.permitted);
  if (!matches(value.program, result.method.program)) {
    throw new TypeError('所存问法和从原表重新算出的推荐问法不一致。请核对原表、允许追问的项和每个分支。');
  }
  if (!matches(value.terms, result.method.terms)) {
    throw new TypeError('原表中的列编号、列名或顺序与取名时不一致。请核对每一问的含义。');
  }
  return result;
}

export function makeMethod(name, record, permitted) {
  return build(name, record, permitted).method;
}

export function serializeMethod(method) {
  return verify(method, false).text;
}

export function parseMethod(text) {
  if (typeof text !== 'string') throw new TypeError('请传入问法文件的 JSON 文本。');
  return verify(json(parseJson, text), true).method;
}
