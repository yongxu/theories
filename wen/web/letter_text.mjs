// One definition or question per line. Name resolution belongs to the reader
// of the book, so the same spelling can survive a change of basic actions.
export const isName = name => typeof name === 'string' && /^(?!不动$)[\u4E00-\u9FFF]{1,8}$/u.test(name);
const nameHint = '名字请用 1 到 8 个汉字，不夹数字、空格或标点。';
const stillHint = '“不动”只能单独写在等号右边。若要接着用，可先写“歇＝不动。”，再用“歇”。';
const questionHint = '请写“甲 ≡ 乙？”或“甲 和 乙 同用吗？”，后一种写法要用空格分开。';

function named(name, fail) {
  if (!isName(name)) fail(name === '不动' ? stillHint : nameHint);
  return name;
}

function readLine(book, line, number, offset) {
  // Keep every non-space character, including unrecognized punctuation.
  // Offsets are half-open UTF-16 ranges for textarea.setSelectionRange.
  function reject(message, at, width) {
    const start = offset + at;
    throw Object.assign(new SyntaxError(`第 ${number} 行第 ${at+1} 列，${message}`),
      {start, end:start + width});
  }
  if (line.length > 500) reject('一行最多写 500 个字符，请拆成几个字来定义。', 500, line.length-500);
  const tokens = [...line.matchAll(/[\u4E00-\u9FFF]+|[（），。？＝=≡]|([^ \t　])/gu)];
  if (!tokens.length) return;
  const unknown = tokens.find(t => t[1]);
  if (unknown) reject('这里只能用汉字、中文括号和标点，定义用“＝”，比较用“≡”。',unknown.index,unknown[0].length);
  let i = 0;
  const peek = () => tokens[i]?.[0];
  const fail = message => reject(message, tokens[i]?.index ?? line.length, peek()?.length ?? 0);
  const gap = () => tokens[i] && tokens[i].index > tokens[i-1].index + tokens[i-1][0].length;
  function take(s) {
    if (peek() !== s) return false;
    i++;
    return true;
  }
  function finish(list, item, print) {
    if (peek()) fail('这里多了内容。步骤用“，”分开，下一句请另起一行。');
    // An omitted stop or a compact ≡ can make the printed line longer.
    if (print(item).length > 500) reject('按完整写法一行会超过 500 个字符，请先给一部分取名。', 0, line.length);
    list.push(item);
  }
  function term(depth = 0) {
    if (!peek() || ['，','）','。','？'].includes(peek())) {
      fail(depth ? '这里少了一个参数，请补上或删去多余的逗号。' : '这里缺了一个名字或调用，例如“叠（甲）”。');
    }
    const name = named(peek(), fail);
    take(name);
    const args = [];
    if (take('（')) {
      if (depth === 8) fail('调用最多套 8 层，请把内层另取一个名字。');
      if (peek() === '）') fail('括号里缺了参数。没有参数时只写名字。');
      do {
        if (args.length === 3) fail('每个字最多带 3 个参数。');
        args.push(term(depth+1));
      } while (take('，'));
      if (!take('）')) fail('请用“，”分隔参数，用“）”结束。');
    }
    return {name,args};
  }
  if (tokens.length === 2 && tokens[1][0] === '？') fail(questionHint);
  const left = term();
  if (take('＝') || take('=')) {
    if (book.claims.length) reject('请把所有定义移到问句之前。', 0, line.length);
    if (book.defs.length === 24) reject('一份最多写 24 个定义。', 0, line.length);
    if (left.args.some(arg => arg.args.length)) reject('等号左边的参数只能写名字。', 0, tokens[i-1].index);
    const body = [];
    if (take('不动')) {
      if (peek() && peek() !== '。') fail(stillHint);
    } else {
      if (!peek() || peek() === '。') fail('等号右边请写步骤。确实不做任何事时写“不动”。');
      do {
        if (body.length === 16) fail('一个定义最多写 16 步，请将一部分另取一个名字。');
        body.push(term());
      } while (take('，'));
    }
    take('。');
    finish(book.defs, {name:left.name, args:left.args.map(arg => arg.name), body}, printDef);
  } else {
    const words = !take('≡');
    if (words && !(gap() && take('和') && gap())) fail('定义用“＝”。' + questionHint);
    const right = term();
    if (words && !(gap() && take('同用吗'))) fail(questionHint);
    if (!take('？')) fail('问句末尾请加“？”。');
    if (book.claims.length === 8) reject('一份最多写 8 个问句。', 0, line.length);
    finish(book.claims, {left,right}, printClaim);
  }
}

export function parseBook(text) {
  if (typeof text !== 'string') throw new TypeError('请逐行写出定义和问句。');
  const book = {defs:[],claims:[]};
  let number = 0;
  for (const row of text.matchAll(/([^\r\n]*)(?:\r\n?|\n|$)/gu)) {
    readLine(book, row[1], ++number, row.index);
  }
  return book;
}

const invalid = message => { throw new TypeError(message); };
const call = (name,args) => named(name,invalid) + (args.length ? '（' + args.join('，') + '）' : '');
function each(items, print) {
  if (!Array.isArray(items)) invalid('请按原顺序列出各项，空表不能省略。');
  return Array.from(items,print);
}

export function printTerm({name,args}) {
  return call(name,each(args,printTerm));
}

export function printDef({name,args,body}) {
  const head = call(name,each(args,arg => named(arg,invalid)));
  return head + '＝' + (each(body,printTerm).join('，') || '不动') + '。';
}

export function printClaim({left,right}) {
  return printTerm(left) + ' 和 ' + printTerm(right) + ' 同用吗？';
}

export function printBook({defs,claims}) {
  return [...each(defs,printDef), ...each(claims,printClaim)].join('\n');
}
