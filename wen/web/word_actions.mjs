function checkWord(word, count) {
  if (!Array.isArray(word)) throw new TypeError('请依次列出词里的动作编号。');
  for (const a of word) {
    if (!Number.isInteger(a) || a < 0 || a >= count) throw new RangeError('词里有动作表以外的编号。');
  }
}

function follow(step, state, word) {
  for (const a of word) state = step[state][a];
  return state;
}

function reachable(step, learned) {
  const seen = new Set([learned.of[0]]);
  const queue = [{state: 0, prefix: []}];
  for (const {state,prefix} of queue) {
    for (const [a, next] of step[state].entries()) {
      const id = learned.of[next];
      if (!seen.has(id)) {
        seen.add(id);
        queue.push({state: next, prefix: [...prefix, a]});
      }
    }
  }
  return queue;
}

// Prefixes reaching the same learned class admit exactly the same suffix tests
// after either word. BFS keeps the shortest, lexicographically first such prefix.
export function compareWords({step}, learned, left, right) {
  checkWord(left, step[0].length);
  checkWord(right, step[0].length);
  let best = null, length = Infinity;
  for (const {state, prefix} of reachable(step, learned)) {
    if (prefix.length >= length) break;
    const test = learned.distinguish(follow(step, state, left), follow(step, state, right));
    // Ties already favor the earlier prefix. distinguish breaks suffix and question ties.
    if (test && prefix.length + test.actions.length < length) {
      best = {prefix, suffix: test.actions, question: test.question, left: test.left, right: test.right};
      length = prefix.length + test.actions.length;
    }
  }
  return best;
}

// Only reachable classes can supply a prefix. One representative suffices since
// each action respects learned equivalence. The last index denotes doing nothing.
export function actionNames({step}, learned) {
  const empty = step[0].length, prefixes = reachable(step, learned);
  const ids = new Map(), classes = [], of = [];
  for (let a = 0; a <= empty; a++) {
    const effect = prefixes.map(({state}) => learned.of[a === empty ? state : step[state][a]]);
    const key = effect.join(',');
    if (!ids.has(key)) ids.set(key, ids.size);
    const id = ids.get(key);
    (classes[id] ??= []).push(a);
    of.push(id);
  }
  return {classes, of};
}
