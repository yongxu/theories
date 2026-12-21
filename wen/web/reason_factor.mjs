import {evaluateForm, forms} from './reason_forms.mjs';

function vector(n, root) {
  let bits = 0;
  for (let i = 0; i < 2 ** n; i++) {
    const values = Array.from({length: n}, (_, j) => Boolean(i & (1 << j)));
    if (evaluateForm(root, values)) bits |= 1 << i;
  }
  return bits;
}

// Rewrite one already selected function, including its answers on unseen
// inputs. Only the supplement is minimized, within this two-mention search.
export function factor(n, part, candidate) {
  const pool = forms(n);
  const bits = vector(n, part);
  if (candidate.bits !== vector(n, candidate.root)) throw new TypeError('候选式与它的真值表不一致。');
  if (bits === candidate.bits) return {op: null, rest: null};
  for (const rest of pool) {
    if (rest.cost > 2) break;
    if (!rest.cost || rest.bits === candidate.bits) continue;
    if ((bits & rest.bits) === candidate.bits) return {op: 'and', rest: rest.root};
    if ((bits | rest.bits) === candidate.bits) return {op: 'or', rest: rest.root};
  }
  return null;
}
