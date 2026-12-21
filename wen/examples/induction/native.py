"""Render inferred sharing constraints and their proofs in native Wen."""
from __future__ import annotations

from itertools import product

if __package__:
    from .learn import Matching, Word
else:
    from learn import Matching, Word


def _join(terms, op="合", empty="真"):
    if not terms:
        return empty
    result = terms[-1]
    for term in reversed(terms[:-1]):
        result = f"({op} {term} {result})"
    return result


def _project(terms, index, proof):
    """Select one conjunct from the right-associated tree built by _join."""
    for i in range(len(terms) - 1):
        side = "左" if i == index else "右"
        proof = f"(合{side} {terms[i]} {_join(terms[i + 1:])} {proof})"
        if i == index:
            break
    return proof


def _blocks(n, masks, predicates):
    blocks = []
    for i, mask in enumerate(masks):
        if type(mask) is not int or not 0 < mask < 1 << n:
            raise ValueError("expected a nonempty subset of the predicate slots")
        if any(m >= mask or m & mask == m for m in masks[:i]):
            raise ValueError("expected a sorted antichain")
        terms = [f"({p} x)" for j, p in enumerate(predicates) if mask & (1 << j)]
        blocks.append((terms, f"((@ 有 1) A (函 ([x : A]) {_join(terms)}))"))
    return blocks


def _each(predicates, blocks):
    # For a repeated predicate one supporting block suffices.
    claims = [claim for _, claim in blocks]
    parts = []
    for p in predicates:
        term = f"({p} x)"
        for i, (terms, claim) in enumerate(blocks):
            if term not in terms:
                continue
            goal = f"((@ 有 1) A {p})"
            witness = _project(claims, i, "h")
            evidence = _project(terms, terms.index(term), "hx")
            intro = (f"(析 {witness} : (函 ([_ : {claim}]) {goal})\n"
                     f"    [有立 (x hx) => ((@ 有立 1) A {p} x {evidence})])")
            parts.append((goal, intro))
            break
    if not parts:
        return "真", "真立"
    goal, proof = parts.pop()
    for left, intro in reversed(parts):
        proof = f"(合立 {left} {goal}\n  {intro}\n  {proof})"
        goal = f"(合 {left} {goal})"
    return goal, proof


def emit(n: int, blocks: tuple[int, ...]) -> str:
    """One existential per maximal block. Each bit i stands for Pi."""
    return emit_choices(n, (blocks,))


def _body(families):
    return _join([_join([c for _, c in family]) for family in families], "分命", "空")


def _signature(predicates):
    return "[A : (型 零)] " + " ".join(f"[{p} : (箭 A 理境)]" for p in predicates)


def _reuse(earlier, predicates, body):
    """Match complete closed subterms under all slot substitutions.

    Templates and terms are canonical, fully parenthesized and generated here.
    No arbitrary text, partial tokens or free witness variables enter the match.
    """
    arity, word = earlier
    if type(arity) is not int or not 1 <= arity <= 4:
        raise ValueError("reuse supports one to four earlier predicates")
    params = [f"P{i}" for i in range(arity)]

    def render(bindings):
        return _body([_blocks(arity, masks, bindings) for masks in word])

    original = render(params)
    if not all(f"({p} x)" in original for p in params):
        return ""
    factored = body
    for binding in product(predicates, repeat=arity):
        expr = render(binding)
        call = f"(旧字 A {' '.join(binding)})"
        if len(call) < len(expr):
            factored = factored.replace(expr, call)
    if factored == body:
        return ""
    args = " ".join(predicates)
    return f"""
(出 用 透 旧字|earlier (理)
  ({_signature(params)}) : 理境 :=
  {original})

(出 用 透 再用|factored (理)
  ({_signature(predicates)}) : 理境 :=
  {factored})

(出 律 藏 再用展开|expandFactored (理)
  ({_signature(predicates)}) : ((@ 同 1) 理境 (再用 A {args}) (新字 A {args})) :=
  ((@ 同反 1) 理境 (新字 A {args})))
"""


def _separate(n, masks):
    if not 1 <= len(masks) <= 3 or any(type(m) is not int or not 0 <= m < 1 << n for m in masks):
        raise ValueError("invalid matching requirements")
    facts = [f"(P{j} x{i})" for i, mask in enumerate(masks) for j in range(n) if mask & (1 << j)]
    facts += [f"(非 ((@ 同 1) A x{i} x{j}))" for j in range(len(masks)) for i in range(j)]
    body = _join(facts)
    for i in reversed(range(len(masks))):
        body = f"((@ 有 1) A (函 ([x{i} : A]) {body}))"
    return body


def emit_choices(n: int, choices: Word | Matching, *, earlier=None) -> str:
    """Disjoin alternative block families. No choices is false, ((),) is true."""
    if type(n) is not int or not 1 <= n <= 6:
        raise ValueError("expected 1 to 6 predicate slots")
    predicates = [f"P{i}" for i in range(n)]
    params = _signature(predicates)
    if isinstance(choices, Matching):
        if earlier or choices.n != n or n > 3:
            raise ValueError("incompatible matching interface")
        families = []
        body = _join([_separate(n, m) for m in choices.choices], "分命", "空")
    else:
        families = [_blocks(n, masks, predicates) for masks in choices]
        body = _body(families)
    reuse = _reuse(earlier, predicates, body) if earlier else ""
    law = ""
    if len(families) == 1:
        goal, proof = _each(predicates, families[0])
        law = f"""
(出 律 藏 各有|eachExists (理)
  ({params} [h : (新字 A {' '.join(predicates)})])
  : {goal} :=
  {proof})
"""
    objects = " ".join(f"[b{i} : B]" for i in range(n))
    sections = " ".join(f"(R b{i})" for i in range(n))
    return f"""(子 INDUCTION|"新字"|"Induction"
(出 用 透 新字|learned (理)
  ({params}) : 理境 :=
  {body})
{law}
(出 用 透 联用|related (理)
  ([A : (型 零)] [B : (型 零)] [R : (箭 B A 理境)] {objects}) : 理境 :=
  (新字 A {sections}))
{reuse})
"""
