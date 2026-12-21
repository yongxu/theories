const roots = new WeakMap();

// Every form edit sequence keeps the last d entries of the input, removes
// up to r from their end, then adds a fixed suffix. Appending can shrink d.
// Undo pops the suffix first, then increases r. Set and clear discard the
// input. Thus d,r in 0..4 and 31 possible suffixes bound even the raw effects.
const maxEffects = 5 * 5 * 31;

function enumerate({machine:{step}, learned:{classes,of}}) {
  const move = classes.map(([s]) => step[s].map(t => of[t]));
  const reachable = new Set([of[0]]);
  for (const s of reachable) for (const t of move[s]) reachable.add(t);

  // The effect lists the destination of each reachable class. Equal lists
  // stay equal under every continuation. Map visits insertions in FIFO order,
  // so the first path to each effect is shortest, then first in action order.
  const root = {effect:[...reachable], path:[], next:[]};
  const seen = new Map([[root.effect.join(','),root]]);
  for (const node of seen.values()) {
    for (let a = 0; a < step[0].length; a++) {
      const effect = node.effect.map(s => move[s][a]);
      const key = effect.join(',');
      if (!seen.has(key)) {
        if (seen.size >= maxEffects) {
          throw new RangeError(`不同作用超过 ${maxEffects} 种，未能穷尽，无法判断有没有更短的写法。`);
        }
        seen.set(key,{effect,path:[...node.path,a],next:[]});
      }
      node.next.push(seen.get(key));
    }
  }
  return root;
}

// A suggestion for this form and its current uses only. Keep the original
// strokes intact so a later change of uses can separate the two writings.
export function shorter(lab,path) {
  if (!Array.isArray(path)) throw new TypeError('请依次列出词里的动作编号。');
  if (!roots.has(lab)) roots.set(lab,enumerate(lab));
  let node = roots.get(lab);
  for (const a of path) {
    if (!Number.isInteger(a) || a < 0 || a >= node.next.length) {
      throw new RangeError('词里有动作表以外的编号。');
    }
    node = node.next[a];
  }
  return node.path.length < path.length ? [...node.path] : null;
}
