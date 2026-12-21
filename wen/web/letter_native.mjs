import {actions} from './word_wenz.mjs';
import {isName} from './letter_text.mjs';

// Keep user names (including local parameters) disjoint from the bootstrap
// vocabulary, the six primitives, and the implicit state argument 原.
const prefix = '新字';
const stateBinder = '[原 : 词态]) : 词态 := ';
const maxSteps = 16, maxArgs = 3, maxDepth = 8;

function userName(name) {
  if (!isName(name) || actions.includes(name)) {
    throw new Error('新字和空位请用一至八个汉字，避开已有的基本动作。');
  }
  return prefix + name;
}

function bounded(text) {
  if (typeof text !== 'string' || !text.length || text.length > 16384) {
    throw new RangeError('一行原生《文》须有内容，最多 16384 个字符。');
  }
  return text;
}

// Only the outer call receives a state. Its arguments are still actions.
function render(term, depth, input) {
  if (depth > maxDepth) throw new RangeError('动作的参数最多嵌套八层。');
  if (!Array.isArray(term?.args) || term.args.length > maxArgs) throw new Error('每步最多填三个空位。');
  const parts = [actions.includes(term.name) ? term.name : userName(term.name)];
  for (const arg of term.args) parts.push(render(arg, depth+1));
  if (input !== undefined) parts.push(input);
  return parts.length === 1 ? parts[0] : bounded('(' + parts.join(' ') + ')');
}

export function printDefinition(def) {
  const name = userName(def?.name);
  if (!Array.isArray(def.args) || def.args.length > maxArgs || new Set(def.args).size !== def.args.length) {
    throw new Error('每个字最多留三个空位，名字须各不相同。');
  }
  if (!Array.isArray(def.body) || def.body.length > maxSteps) throw new Error('每个字最多写十六步。');
  const args = Array.from(def.args, arg => '[' + userName(arg) + ' : (箭 词态 词态)] ').join('');
  let value = '原';
  for (const step of def.body) value = render(step, 0, value);
  return bounded('(出 用 透 ' + name + ' (理) (' + args + stateBinder + value + ')');
}

function invalid() {
  throw new Error('请保留完整的一行原生定义，核对名字、空位和动作的括号。');
}

// Read one expression in the named application fragment. Bound recursion
// before descending, even into input that will fail the canonical check.
function expression(text) {
  const word = /[\u4e00-\u9fffA-Za-z0-9_]+/uy;
  let pos = 0;
  function read(depth) {
    if (depth > maxSteps + maxDepth) invalid();
    const call = text[pos] === '(';
    if (call) pos++;
    word.lastIndex = pos;
    const name = word.exec(text)?.[0];
    if (!name) invalid();
    pos += name.length;
    const args = [];
    if (call) {
      do {
        if (text[pos++] !== ' ' || args.length > maxArgs) invalid();
        args.push(read(depth+1));
      } while (text[pos] !== ')');
      pos++;
    }
    return {name, args};
  }
  const tree = read(0);
  if (pos !== text.length) invalid();
  return tree;
}

export function nativeAction(term, input) {
  expression(bounded(input));
  return render(term, 0, input);
}

export function readDefinition(line) {
  const fields = bounded(line).split(stateBinder);
  if (fields.length !== 2 || !line.endsWith(')')) invalid();
  const name = /^\(出 用 透 新字([\u4e00-\u9fff]{1,8}) /u.exec(fields[0])?.[1];
  const args = Array.from(fields[0].matchAll(/\[新字([\u4e00-\u9fff]{1,8}) /gu), m => m[1]);
  const action = t => ({
    name: t.name.startsWith(prefix) ? t.name.slice(prefix.length) : t.name,
    args: t.args.map(action),
  });
  // Peel off the last state argument along the right branch only. All
  // remaining subtrees are action arguments, not earlier steps.
  let term = expression(fields[1].slice(0,-1));
  const body = [];
  while (term.args.length) {
    const input = term.args.pop();
    body.push(action(term));
    term = input;
  }
  if (term.name !== '原') invalid();
  const def = {name, args, body:body.reverse()};
  // Reject *any* difference, including a missing prefix, a changed binder,
  // extra declarations, whitespace or comments. Scope is checked by the caller.
  if (printDefinition(def) !== line) invalid();
  return def;
}
