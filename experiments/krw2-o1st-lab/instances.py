#!/usr/bin/env python3
"""Instance builders for the KRW2 / O1-ST PB-ST lab (killers + non-linear resilient inner suite).

Pure stdlib, `python3 -B -O` safe (zero `assert`).

Families:
  * canonical  : composed formula f-formula[g-formula] (strong-composition respecting by SC1);
  * xor_flat   : for f = XOR_m and g = XOR of parts, flatten f<>g into one XOR of all parts and
                 re-associate greedily (merge two smallest, ties broken ACROSS blocks).  This is the
                 general mechanism behind the Parity_3<>Parity_3 88-leaf killer (Parity_5 xor Parity_4)
                 and creates false-block leaves for every XOR-decomposable inner g;
  * killers    : the two live Obstacle-1 killers of `single_trajectory_walk.py` (88-leaf parity in both
                 orientations; XOR_2<>MAJ_3 rooted at P3's cross-block equitable split M_eq).
"""
from __future__ import annotations

import sys
from pathlib import Path
from typing import Callable, Dict, List, Optional, Sequence, Tuple

_HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parent / "krw-frontier-lab"))

from kw_solver import (  # noqa: E402
    BooleanFunction,
    DeMorganFormula,
    KWGame,
    KWProtocolNode,
    compose_formulas,
    compose_functions,
    formula_to_kw_protocol,
    make_function,
    make_kw_function_game,
    require,
    solve_exact_demorgan_leaves,
    standard_functions,
)
from deficit_atlas import build_optimal_parity_formula, verify_formula_on_function  # noqa: E402
from single_trajectory_walk import build_p3_meq_root_protocol, build_o5_shallow_leaf_protocol  # noqa: E402

Instance = Tuple[str, KWGame, KWProtocolNode, BooleanFunction, BooleanFunction]


def lit(v: int, neg: bool = False) -> DeMorganFormula:
    return DeMorganFormula("lit", var=v, neg=neg)


def f_and(a: DeMorganFormula, b: DeMorganFormula) -> DeMorganFormula:
    return DeMorganFormula("and", left=a, right=b)


def f_or(a: DeMorganFormula, b: DeMorganFormula) -> DeMorganFormula:
    return DeMorganFormula("or", left=a, right=b)


def f_xor(a: DeMorganFormula, b: DeMorganFormula) -> DeMorganFormula:
    return f_or(f_and(a, b.negate()), f_and(a.negate(), b))


def shift(form: DeMorganFormula, off: int) -> DeMorganFormula:
    if form.kind == "lit":
        return lit(form.var + off, form.neg)  # type: ignore[operator]
    return DeMorganFormula(form.kind, left=shift(form.left, off), right=shift(form.right, off))  # type: ignore[arg-type]


# ---------------------------------------------------------------------------
# Inner-function suite (non-linear, resilient, bent)
# ---------------------------------------------------------------------------

def inner_suite() -> Dict[str, Tuple[BooleanFunction, List[Tuple[str, Callable[[int], DeMorganFormula]]]]]:
    """name -> (g, XOR-parts) where each part maps a block offset to a formula on that block.

    XOR-parts are given only for XOR-decomposable g (used by the xor_flat family)."""
    fns = standard_functions()
    res1_4 = make_function("Res1_4", 4, lambda x: ((x & 1) ^ ((x >> 1) & 1) ^ (((x >> 2) & 1) & ((x >> 3) & 1))))
    res2_5 = make_function("Res2_5", 5, lambda x: ((x & 1) ^ ((x >> 1) & 1) ^ ((x >> 2) & 1) ^ (((x >> 3) & 1) & ((x >> 4) & 1))))
    ip6 = make_function("IP_6", 6, lambda x: ((x & 1) & ((x >> 1) & 1)) ^ (((x >> 2) & 1) & ((x >> 3) & 1)) ^ (((x >> 4) & 1) & ((x >> 5) & 1)))
    ip4 = fns["Bent_4"]  # x0x1 xor x2x3 = IP_4
    p3 = fns["Parity_3"]
    return {
        "Parity_3": (p3, [("x0", lambda o: lit(o)), ("x1", lambda o: lit(o + 1)), ("x2", lambda o: lit(o + 2))]),
        "MAJ_3": (fns["MAJ_3"], []),
        "NAE_3": (fns["NAE_3"], []),
        "IP_4": (ip4, [("x0x1", lambda o: f_and(lit(o), lit(o + 1))), ("x2x3", lambda o: f_and(lit(o + 2), lit(o + 3)))]),
        "Res1_4": (res1_4, [("x0", lambda o: lit(o)), ("x1", lambda o: lit(o + 1)),
                            ("x2x3", lambda o: f_and(lit(o + 2), lit(o + 3)))]),
        "Res2_5": (res2_5, [("x0", lambda o: lit(o)), ("x1", lambda o: lit(o + 1)), ("x2", lambda o: lit(o + 2)),
                            ("x3x4", lambda o: f_and(lit(o + 3), lit(o + 4)))]),
        "IP_6": (ip6, [("x0x1", lambda o: f_and(lit(o), lit(o + 1))), ("x2x3", lambda o: f_and(lit(o + 2), lit(o + 3))),
                       ("x4x5", lambda o: f_and(lit(o + 4), lit(o + 5)))]),
    }


def xor_m(m: int) -> BooleanFunction:
    return make_function(f"XOR_{m}", m, lambda x: bin(x).count("1") & 1)


def best_formula(fn: BooleanFunction, cap: int = 12) -> DeMorganFormula:
    res = solve_exact_demorgan_leaves(fn, max_leaves=cap)
    require(res.get("formula") is not None, f"no formula found for {fn.name} within {cap} leaves")
    return res["formula"]


def inner_formula(gname: str, g: BooleanFunction) -> DeMorganFormula:
    if gname.startswith("Parity") or gname.startswith("XOR"):
        return build_optimal_parity_formula(list(range(g.n)))
    if gname == "IP_6":
        parts = [f_and(lit(0), lit(1)), f_and(lit(2), lit(3)), f_and(lit(4), lit(5))]
        return f_xor(f_xor(parts[0], parts[1]), parts[2])
    if gname == "Res2_5":
        return f_xor(build_optimal_parity_formula([0, 1, 2]), f_and(lit(3), lit(4)))
    return best_formula(g, cap=12)


def canonical_instance(m: int, gname: str, g: BooleanFunction) -> Instance:
    f = xor_m(m)
    comp = compose_functions(f, g)
    game = make_kw_function_game(comp)
    f_form = build_optimal_parity_formula(list(range(m)))
    form = compose_formulas(f_form, inner_formula(gname, g), g.n)
    verify_formula_on_function(form, comp)
    return (f"XOR_{m}<>{gname}/canonical", game, formula_to_kw_protocol(form, game), f, g)


def xor_flat_instance(m: int, gname: str, g: BooleanFunction,
                      parts: Sequence[Tuple[str, Callable[[int], DeMorganFormula]]]) -> Optional[Instance]:
    """Flatten XOR_m <> (xor of parts) into one XOR over all m*|parts| parts, greedy cross-block merge."""
    if not parts:
        return None
    f = xor_m(m)
    comp = compose_functions(f, g)
    game = make_kw_function_game(comp)
    items: List[Tuple[int, frozenset, DeMorganFormula]] = []
    for r in range(m):
        for _, pf in parts:
            fm = pf(r * g.n)
            items.append((fm.leaves(), frozenset([r]), fm))
    while len(items) > 1:
        items.sort(key=lambda t: t[0])
        w0 = items[0][0]
        # among items tied with the smallest weight choose a partner from a different block if possible
        first = items[0]
        partner_idx = 1
        cands = [j for j in range(1, len(items)) if items[j][0] == items[1][0]]
        for j in cands:
            if not (items[j][1] & first[1]):
                partner_idx = j
                break
        second = items[partner_idx]
        del items[partner_idx]
        del items[0]
        merged = f_xor(first[2], second[2])
        items.append((merged.leaves(), first[1] | second[1], merged))
        del w0
    form = items[0][2]
    verify_formula_on_function(form, comp)
    return (f"XOR_{m}<>{gname}/xor_flat", game, formula_to_kw_protocol(form, game), f, g)


def _split(words: Sequence[int], mask: int, pred) -> Tuple[int, int]:
    z = o = 0
    mm = mask
    while mm:
        lsb = mm & -mm
        if pred(words[lsb.bit_length() - 1]):
            o |= lsb
        else:
            z |= lsb
        mm ^= lsb
    return z, o


def equality_gadget_protocol(game: KWGame, k: int, gadgets: Sequence[Tuple[int, Sequence[int]]],
                             tail) -> KWProtocolNode:
    """Prepend nested equality gadgets E_t (Theorem B8) to a tail protocol builder.

    Gadget on (block r, coordinates J): Alice announces x_{r,j} for j in J one bit at a time; Bob answers
    one bit [y_{r,J} == announced]; on `no`, Bob names the first j in J with y_{r,j} != x_{r,j}
    (leaf (r, j): a FALSE-block leaf whenever block r agrees on the outer edge); on `yes`, continue with
    the next gadget, finally with `tail(a_mask, b_mask)`.
    """
    aw, bw = game.alice_words, game.bob_words
    require(aw is not None and bw is not None, "game lacks words")

    def leaf(pos: int) -> KWProtocolNode:
        return KWProtocolNode(kind="leaf", output_idx=pos, output_label=game.outputs[pos])

    def build(gi: int, am: int, bm: int) -> KWProtocolNode:
        if gi == len(gadgets):
            return tail(am, bm)
        r, J = gadgets[gi]

        def alice(idx: int, am2: int, w: Tuple[int, ...]) -> KWProtocolNode:
            if idx == len(J):
                return bob_check(am2, w)
            pos = r * k + J[idx]
            a0, a1 = _split(aw, am2, lambda x: (x >> pos) & 1)
            if a0 == 0:
                return alice(idx + 1, a1, w + (1,))
            if a1 == 0:
                return alice(idx + 1, a0, w + (0,))
            return KWProtocolNode(kind="alice", zero_mask=a0, one_mask=a1,
                                  left=alice(idx + 1, a0, w + (0,)), right=alice(idx + 1, a1, w + (1,)))

        def bob_check(am2: int, w: Tuple[int, ...]) -> KWProtocolNode:
            def match(y: int) -> bool:
                return all(((y >> (r * k + J[t])) & 1) == w[t] for t in range(len(J)))
            no_m, yes_m = _split(bw, bm, match)
            if yes_m == 0:
                return no_tree(am2, no_m, w, 0)
            if no_m == 0:
                return build(gi + 1, am2, yes_m)
            return KWProtocolNode(kind="bob", zero_mask=no_m, one_mask=yes_m,
                                  left=no_tree(am2, no_m, w, 0), right=build(gi + 1, am2, yes_m))

        def no_tree(am2: int, bm2: int, w: Tuple[int, ...], idx: int) -> KWProtocolNode:
            pos = r * k + J[idx]
            if idx == len(J) - 1:
                return leaf(pos)
            same, diff = _split(bw, bm2, lambda y: ((y >> pos) & 1) != w[idx])
            if diff == 0:
                return no_tree(am2, same, w, idx + 1)
            if same == 0:
                return leaf(pos)
            return KWProtocolNode(kind="bob", zero_mask=same, one_mask=diff,
                                  left=no_tree(am2, same, w, idx + 1), right=leaf(pos))

        return alice(0, am, ())

    return build(0, game.full_a_mask, game.full_b_mask)


def gadget_instance(m: int, gname: str, g: BooleanFunction, gadgets: Sequence[Tuple[int, Sequence[int]]]) -> Instance:
    f = xor_m(m)
    comp = compose_functions(f, g)
    game = make_kw_function_game(comp)
    form = compose_formulas(build_optimal_parity_formula(list(range(m))), inner_formula(gname, g), g.n)
    verify_formula_on_function(form, comp)
    proto = equality_gadget_protocol(game, g.n, gadgets, lambda am, bm: formula_to_kw_protocol(form, game, am, bm))
    tag = "+".join(f"E[b{r}:{''.join(str(j) for j in J)}]" for r, J in gadgets)
    return (f"XOR_{m}<>{gname}/gadget_{tag}", game, proto, f, g)


def gadget_suite() -> List[Instance]:
    inn = inner_suite()
    fns = standard_functions()
    out: List[Instance] = []
    out.append(gadget_instance(2, "XOR_2", fns["XOR_2"], [(1, [0])]))
    out.append(gadget_instance(2, "Parity_3", inn["Parity_3"][0], [(1, [0, 1])]))
    out.append(gadget_instance(2, "NAE_3", inn["NAE_3"][0], [(1, [0, 1])]))
    out.append(gadget_instance(2, "MAJ_3", inn["MAJ_3"][0], [(1, [0, 1])]))
    out.append(gadget_instance(2, "IP_4", inn["IP_4"][0], [(1, [0, 2])]))
    out.append(gadget_instance(2, "Res1_4", inn["Res1_4"][0], [(1, [0, 2])]))
    out.append(gadget_instance(2, "Parity_4", fns["Parity_4"], [(1, [0, 1, 2])]))
    out.append(gadget_instance(3, "Parity_3", inn["Parity_3"][0], [(1, [0, 1]), (2, [0, 1])]))
    out.append(gadget_instance(2, "Res2_5", inn["Res2_5"][0], [(1, [0, 3])]))
    return out


def parity_k(k: int) -> BooleanFunction:
    return make_function(f"Parity_{k}", k, lambda x: bin(x).count("1") & 1)


def parity_gadget_family(k: int) -> Instance:
    """P_k = E[b1 : 0..k-2] in front of the canonical XOR_2 <> Parity_k protocol (draft T4d).

    On the two outer edges with i = 0 every legitimate leaf has KL - length = k - 4 exactly."""
    require(k >= 2, "k >= 2")
    return gadget_instance(2, f"Parity_{k}", parity_k(k), [(1, list(range(k - 1)))])


def killer_instances() -> List[Instance]:
    fns = standard_functions()
    out: List[Instance] = []
    p3 = fns["Parity_3"]
    comp = compose_functions(p3, p3)
    game = make_kw_function_game(comp)
    p9 = build_optimal_parity_formula(list(range(9)))
    verify_formula_on_function(p9, comp)
    out.append(("Parity_3<>Parity_3/88leaf_P5xP4", game, formula_to_kw_protocol(p9, game), p3, p3))
    t1 = DeMorganFormula("and", left=p9.left.right, right=p9.left.left)  # type: ignore[union-attr]
    t2 = DeMorganFormula("and", left=p9.right.right, right=p9.right.left)  # type: ignore[union-attr]
    p9b = DeMorganFormula("or", left=t1, right=t2)
    verify_formula_on_function(p9b, comp)
    out.append(("Parity_3<>Parity_3/88leaf_P4first", game, formula_to_kw_protocol(p9b, game), p3, p3))
    can = compose_formulas(build_optimal_parity_formula([0, 1, 2]), build_optimal_parity_formula([0, 1, 2]), 3)
    verify_formula_on_function(can, comp)
    out.append(("Parity_3<>Parity_3/canonical_100leaf", game, formula_to_kw_protocol(can, game), p3, p3))
    kw_meq, proto_meq = build_p3_meq_root_protocol()
    out.append(("XOR_2<>MAJ_3/P3_Meq_root", kw_meq, proto_meq, fns["XOR_2"], fns["MAJ_3"]))
    kw_sh, proto_sh = build_o5_shallow_leaf_protocol(fns["XOR_2"], fns["MAJ_3"])
    out.append(("XOR_2<>MAJ_3/O5_shallow_Rsh", kw_sh, proto_sh, fns["XOR_2"], fns["MAJ_3"]))
    return out


def full_suite(include_large: bool = True) -> List[Instance]:
    out = killer_instances()
    for gname, (g, parts) in inner_suite().items():
        if gname == "Parity_3":
            continue  # covered by killers (m = 3)
        if (not include_large) and g.n >= 5:
            continue
        out.append(canonical_instance(2, gname, g))
        fl = xor_flat_instance(2, gname, g, parts)
        if fl is not None:
            out.append(fl)
    out.extend(gadget_suite())
    return out
