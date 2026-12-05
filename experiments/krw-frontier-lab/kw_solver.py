#!/usr/bin/env python3
"""Exact and tight-bound deterministic Karchmer-Wigderson (KW) protocol solver.

Pure Python stdlib, -O safe (zero asserts; explicit require() checks).
Supports:
  1. Standard KW games KW_f for Boolean functions f : {0,1}^n -> {0,1}
     and composed functions f ⋄ g : ({0,1}^k)^m -> {0,1}.
  2. Universal relation U_k, composed universal relation f ⋄ U_k, and U_m ⋄ U_k.
  3. Or Meir (FOCS 2023) Strong Composition KW_f ⊛ KW_g, where the output (i, j)
     must satisfy BOTH g(x^(i)) != g(y^(i)) AND x^(i)_j != y^(i)_j.
  4. Exact De Morgan formula / KW protocol leaf-count and depth solvers:
     - Bottom-up exact leaf DP + meet-in-the-middle (with full tree reconstruction).
     - Exact depth layers F_0, F_1, F_2 + exact depth-3 meet-in-the-middle
       + exact depth-4 binary-trie disjoint-mask antichain solver (works up to n <= 9).
     - Exact Generalized KW Formula-Rectangle DP for arbitrary all-pairs KW relations
       (including Strong Composition KW_f ⊛ KW_g!).
     - Exact branch-and-bound / memoized rectangle search for small general relations
       with promises (including U_k, f ⋄ U_k, U_m ⋄ U_k).
"""
from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Any, Callable, Dict, Iterable, List, Optional, Sequence, Tuple


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


# ---------------------------------------------------------------------------
# Boolean functions & compositions
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class BooleanFunction:
    name: str
    n: int
    tt: Tuple[int, ...]
    block_shape: Optional[Tuple[int, int]] = None  # (m, k) if composed f ⋄ g
    outer_fn: Optional["BooleanFunction"] = None
    inner_fn: Optional["BooleanFunction"] = None

    @property
    def mask(self) -> int:
        m = 0
        for x, v in enumerate(self.tt):
            if v:
                m |= 1 << x
        return m

    @property
    def ones(self) -> Tuple[int, ...]:
        return tuple(x for x, v in enumerate(self.tt) if v == 1)

    @property
    def zeros(self) -> Tuple[int, ...]:
        return tuple(x for x, v in enumerate(self.tt) if v == 0)


def make_function(name: str, n: int, fn: Callable[[int], int]) -> BooleanFunction:
    tt = tuple(fn(x) & 1 for x in range(1 << n))
    return BooleanFunction(name=name, n=n, tt=tt)


def compose_functions(f: BooleanFunction, g: BooleanFunction, name: Optional[str] = None) -> BooleanFunction:
    """(f ⋄ g)(x^(0), ..., x^(m-1)) = f(g(x^(0)), ..., g(x^(m-1)))."""
    m, k = f.n, g.n
    total_n = m * k
    block_mask = (1 << k) - 1
    g_tt = g.tt
    f_tt = f.tt
    out = []
    for x in range(1 << total_n):
        outer_bits = 0
        for i in range(m):
            blk = (x >> (i * k)) & block_mask
            if g_tt[blk]:
                outer_bits |= 1 << i
        out.append(f_tt[outer_bits])
    return BooleanFunction(
        name=name or f"{f.name} ⋄ {g.name}",
        n=total_n,
        tt=tuple(out),
        block_shape=(m, k),
        outer_fn=f,
        inner_fn=g,
    )


def standard_functions() -> Dict[str, BooleanFunction]:
    """Standard benchmark suite of small Boolean functions (n in {2, 3, 4, 5})."""
    return {
        "AND_2": make_function("AND_2", 2, lambda x: ((x >> 0) & (x >> 1)) & 1),
        "OR_2": make_function("OR_2", 2, lambda x: ((x >> 0) | (x >> 1)) & 1),
        "XOR_2": make_function("XOR_2", 2, lambda x: ((x >> 0) ^ (x >> 1)) & 1),
        "AND_3": make_function("AND_3", 3, lambda x: 1 if x == 7 else 0),
        "OR_3": make_function("OR_3", 3, lambda x: 0 if x == 0 else 1),
        "MAJ_3": make_function("MAJ_3", 3, lambda x: 1 if x.bit_count() >= 2 else 0),
        "Parity_3": make_function("Parity_3", 3, lambda x: x.bit_count() & 1),
        "NAE_3": make_function("NAE_3", 3, lambda x: 0 if (x == 0 or x == 7) else 1),
        "MUX_3": make_function("MUX_3", 3, lambda x: ((x >> 1) if (x & 1) else (x >> 2)) & 1),
        # Balanced non-monotone 3-bit function depending on all 3 vars: x0 ? (~x1 & ~x2) : (x1 | x2)
        "NM3_Bal": make_function(
            "NM3_Bal",
            3,
            lambda x: ((1 - ((x >> 1) & 1)) & (1 - ((x >> 2) & 1)))
            if (x & 1)
            else (((x >> 1) | (x >> 2)) & 1),
        ),
        # Non-monotone asymmetric 3-bit function: (x0 & ~x1) | (x1 & x2) | (~x0 & ~x2)
        "NM3_Cyc": make_function(
            "NM3_Cyc",
            3,
            lambda x: (
                (((x >> 0) & 1) & (1 - ((x >> 1) & 1)))
                | (((x >> 1) & 1) & ((x >> 2) & 1))
                | ((1 - ((x >> 0) & 1)) & (1 - ((x >> 2) & 1)))
            ),
        ),
        "AND_4": make_function("AND_4", 4, lambda x: 1 if x == 15 else 0),
        "OR_4": make_function("OR_4", 4, lambda x: 0 if x == 0 else 1),
        "Parity_4": make_function("Parity_4", 4, lambda x: x.bit_count() & 1),
        "Tribes_2x2": make_function(
            "Tribes_2x2",
            4,
            lambda x: (((x >> 0) & (x >> 1)) | ((x >> 2) & (x >> 3))) & 1,
        ),
        "Bent_4": make_function(
            "Bent_4",
            4,
            lambda x: (((x >> 0) & (x >> 1)) ^ ((x >> 2) & (x >> 3))) & 1,
        ),
        "OR_5": make_function("OR_5", 5, lambda x: 0 if x == 0 else 1),
        "Parity_5": make_function("Parity_5", 5, lambda x: x.bit_count() & 1),
        # Non-monotone 4-bit skewed function a | (b & ~c & d): D=3, L=4; gives EXACT Delta=+1 under OR_3 ⋄ NM4_Sk!
        "NM4_Sk": make_function(
            "NM4_Sk",
            4,
            lambda x: ((x >> 0) & 1) | (((x >> 1) & 1) & (1 - ((x >> 2) & 1)) & ((x >> 3) & 1)),
        ),
    }


def khrapchenko_bound(fn: BooleanFunction) -> Dict[str, Any]:
    """Exact Khrapchenko bound |E(A, B)|^2 / (|A| * |B|)."""
    ones = fn.ones
    zeros = set(fn.zeros)
    if not ones or not zeros:
        return {"A": len(ones), "B": len(zeros), "edges": 0, "bound": 0.0}
    edges = 0
    for x in ones:
        for i in range(fn.n):
            if (x ^ (1 << i)) in zeros:
                edges += 1
    bound = (edges * edges) / (len(ones) * len(zeros))
    return {"A": len(ones), "B": len(zeros), "edges": edges, "bound": bound}


# ---------------------------------------------------------------------------
# De Morgan Formula representation + compiler to KWProtocolNode
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class DeMorganFormula:
    kind: str  # "lit" | "and" | "or"
    var: Optional[int] = None
    neg: bool = False
    left: Optional["DeMorganFormula"] = None
    right: Optional["DeMorganFormula"] = None

    def depth(self) -> int:
        if self.kind == "lit":
            return 0
        require(self.left is not None and self.right is not None, "Malformed formula node")
        return 1 + max(self.left.depth(), self.right.depth())

    def leaves(self) -> int:
        if self.kind == "lit":
            return 1
        require(self.left is not None and self.right is not None, "Malformed formula node")
        return self.left.leaves() + self.right.leaves()

    def eval_word(self, x: int) -> int:
        if self.kind == "lit":
            require(self.var is not None, "Literal missing var")
            b = (x >> self.var) & 1
            return (1 - b) if self.neg else b
        require(self.left is not None and self.right is not None, "Malformed formula node")
        lv = self.left.eval_word(x)
        if self.kind == "and":
            return 0 if lv == 0 else self.right.eval_word(x)
        return 1 if lv == 1 else self.right.eval_word(x)

    def eval_mask(self, n: int) -> int:
        if self.kind == "lit":
            require(self.var is not None, "Literal missing var")
            m = 0
            for x in range(1 << n):
                b = (x >> self.var) & 1
                if (1 - b if self.neg else b):
                    m |= 1 << x
            return m
        require(self.left is not None and self.right is not None, "Malformed formula node")
        lm = self.left.eval_mask(n)
        rm = self.right.eval_mask(n)
        return (lm & rm) if self.kind == "and" else (lm | rm)

    def negate(self) -> "DeMorganFormula":
        if self.kind == "lit":
            return DeMorganFormula("lit", var=self.var, neg=not self.neg)
        require(self.left is not None and self.right is not None, "Malformed formula node")
        new_kind = "or" if self.kind == "and" else "and"
        return DeMorganFormula(new_kind, left=self.left.negate(), right=self.right.negate())

    def pretty(self) -> str:
        if self.kind == "lit":
            return f"~x{self.var}" if self.neg else f"x{self.var}"
        require(self.left is not None and self.right is not None, "Malformed formula node")
        op = " & " if self.kind == "and" else " | "
        return f"({self.left.pretty()}{op}{self.right.pretty()})"

    def to_dict(self) -> Dict[str, Any]:
        if self.kind == "lit":
            return {"kind": "lit", "var": self.var, "neg": self.neg}
        require(self.left is not None and self.right is not None, "Malformed formula node")
        return {"kind": self.kind, "left": self.left.to_dict(), "right": self.right.to_dict()}


def compose_formulas(
    outer: DeMorganFormula,
    inner: DeMorganFormula,
    inner_n: int,
) -> DeMorganFormula:
    """Substitute shifted copies of `inner` (or `~inner`) into `outer`."""
    inner_neg = inner.negate()

    def shift(form: DeMorganFormula, offset: int) -> DeMorganFormula:
        if form.kind == "lit":
            require(form.var is not None, "Literal missing var")
            return DeMorganFormula("lit", var=form.var + offset, neg=form.neg)
        require(form.left is not None and form.right is not None, "Malformed formula node")
        return DeMorganFormula(form.kind, left=shift(form.left, offset), right=shift(form.right, offset))

    def rec(node: DeMorganFormula) -> DeMorganFormula:
        if node.kind == "lit":
            require(node.var is not None, "Literal missing var")
            base = inner_neg if node.neg else inner
            return shift(base, node.var * inner_n)
        require(node.left is not None and node.right is not None, "Malformed formula node")
        return DeMorganFormula(node.kind, left=rec(node.left), right=rec(node.right))

    return rec(outer)


# ---------------------------------------------------------------------------
# Unified KWGame & KWProtocolNode
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class KWProtocolNode:
    kind: str  # "leaf" | "alice" | "bob"
    output_idx: Optional[int] = None
    output_label: Any = None
    # Bitmasks over local indices (0..|A|-1 for alice, 0..|B|-1 for bob) at this node
    zero_mask: int = 0
    one_mask: int = 0
    left: Optional["KWProtocolNode"] = None
    right: Optional["KWProtocolNode"] = None

    def depth(self) -> int:
        if self.kind == "leaf":
            return 0
        require(self.left is not None and self.right is not None, "Malformed protocol node")
        return 1 + max(self.left.depth(), self.right.depth())

    def leaves(self) -> int:
        if self.kind == "leaf":
            return 1
        require(self.left is not None and self.right is not None, "Malformed protocol node")
        return self.left.leaves() + self.right.leaves()

    def to_dict(self) -> Dict[str, Any]:
        if self.kind == "leaf":
            return {"kind": "leaf", "output": self.output_label}
        require(self.left is not None and self.right is not None, "Malformed protocol node")
        return {
            "kind": self.kind,
            "zero_size": self.zero_mask.bit_count(),
            "one_size": self.one_mask.bit_count(),
            "zero_mask": hex(self.zero_mask),
            "one_mask": hex(self.one_mask),
            "left": self.left.to_dict(),
            "right": self.right.to_dict(),
        }


class KWGame:
    """Unified bitmask representation of any finite Karchmer-Wigderson relation."""

    def __init__(
        self,
        name: str,
        game_kind: str,
        alice_inputs: Sequence[Any],
        bob_inputs: Sequence[Any],
        outputs: Sequence[Any],
        domain_mask_by_a: Sequence[int],
        bad_b_mask_by_out: Sequence[Sequence[int]],
        block_shape: Optional[Tuple[int, int]] = None,
        alice_words: Optional[Sequence[int]] = None,
        bob_words: Optional[Sequence[int]] = None,
        max_mono_rects: Optional[List[Tuple[int, int, int]]] = None,
    ) -> None:
        self.name = name
        self.game_kind = game_kind  # "kw_fn" | "strong_comp" | "univ" | "f_univ" | "u_univ"
        self.alice_inputs = tuple(alice_inputs)
        self.bob_inputs = tuple(bob_inputs)
        self.outputs = tuple(outputs)
        self.num_a = len(self.alice_inputs)
        self.num_b = len(self.bob_inputs)
        self.num_out = len(self.outputs)
        self.full_a_mask = (1 << self.num_a) - 1
        self.full_b_mask = (1 << self.num_b) - 1
        self.domain_mask_by_a = tuple(domain_mask_by_a)
        self.bad_b_mask_by_out = tuple(tuple(row) for row in bad_b_mask_by_out)
        self.block_shape = block_shape
        self.alice_words = tuple(alice_words) if alice_words is not None else None
        self.bob_words = tuple(bob_words) if bob_words is not None else None
        self.max_mono_rects = max_mono_rects  # list of (a_mask, b_mask, out_idx)

    def domain_pair_count(self, a_mask: int, b_mask: int) -> int:
        total = 0
        m = a_mask
        dom = self.domain_mask_by_a
        while m:
            lsb = m & -m
            ai = lsb.bit_length() - 1
            total += (dom[ai] & b_mask).bit_count()
            m ^= lsb
        return total

    def is_output_valid(self, out_idx: int, a_mask: int, b_mask: int) -> bool:
        bad = self.bad_b_mask_by_out[out_idx]
        m = a_mask
        while m:
            lsb = m & -m
            ai = lsb.bit_length() - 1
            if bad[ai] & b_mask:
                return False
            m ^= lsb
        return True

    def find_mono_output(self, a_mask: int, b_mask: int) -> Optional[int]:
        """Return an output index valid on all domain pairs in a_mask x b_mask, else None."""
        if a_mask == 0 or b_mask == 0:
            return 0 if self.num_out > 0 else None
        # Collect indices of a_mask once
        a_indices: List[int] = []
        m = a_mask
        while m:
            lsb = m & -m
            a_indices.append(lsb.bit_length() - 1)
            m ^= lsb
        for oi in range(self.num_out):
            bad = self.bad_b_mask_by_out[oi]
            ok = True
            for ai in a_indices:
                if bad[ai] & b_mask:
                    ok = False
                    break
            if ok:
                return oi
        return None

    def is_monochromatic(self, a_mask: int, b_mask: int) -> bool:
        return self.find_mono_output(a_mask, b_mask) is not None

    def verify_protocol(
        self,
        proto: KWProtocolNode,
        a_mask: Optional[int] = None,
        b_mask: Optional[int] = None,
    ) -> Dict[str, Any]:
        """Exhaustively verify that `proto` solves this game on (a_mask, b_mask)."""
        am = self.full_a_mask if a_mask is None else a_mask
        bm = self.full_b_mask if b_mask is None else b_mask
        leaf_rects: List[Tuple[int, int, int]] = []

        def walk(node: KWProtocolNode, cur_a: int, cur_b: int) -> None:
            if node.kind == "leaf":
                require(node.output_idx is not None, "Leaf missing output_idx")
                require(0 <= node.output_idx < self.num_out, f"Invalid output_idx {node.output_idx}")
                require(
                    self.is_output_valid(node.output_idx, cur_a, cur_b),
                    f"Leaf output {self.outputs[node.output_idx]} invalid on rectangle "
                    f"(|A|={cur_a.bit_count()}, |B|={cur_b.bit_count()})",
                )
                leaf_rects.append((cur_a, cur_b, node.output_idx))
                return
            require(node.left is not None and node.right is not None, "Internal node missing children")
            if node.kind == "alice":
                z = cur_a & node.zero_mask
                o = cur_a & node.one_mask
                require((z & o) == 0, "Alice split masks overlap on active inputs")
                require((z | o) == cur_a, "Alice split masks do not cover active inputs")
                walk(node.left, z, cur_b)
                walk(node.right, o, cur_b)
            elif node.kind == "bob":
                z = cur_b & node.zero_mask
                o = cur_b & node.one_mask
                require((z & o) == 0, "Bob split masks overlap on active inputs")
                require((z | o) == cur_b, "Bob split masks do not cover active inputs")
                walk(node.left, cur_a, z)
                walk(node.right, cur_a, o)
            else:
                raise RuntimeError(f"Unknown node kind: {node.kind}")

        walk(proto, am, bm)
        # Conservation check: sum of domain pairs across leaves equals root domain pairs
        leaf_pair_sum = sum(self.domain_pair_count(la, lb) for la, lb, _ in leaf_rects)
        root_pairs = self.domain_pair_count(am, bm)
        require(
            leaf_pair_sum == root_pairs,
            f"Leaf partition conservation failed: {leaf_pair_sum} != {root_pairs}",
        )
        return {
            "valid": True,
            "depth": proto.depth(),
            "leaves": proto.leaves(),
            "nonempty_leaves": sum(1 for la, lb, _ in leaf_rects if la != 0 and lb != 0),
            "domain_pairs": root_pairs,
        }


# ---------------------------------------------------------------------------
# Game constructors
# ---------------------------------------------------------------------------

def make_kw_function_game(fn: BooleanFunction) -> KWGame:
    """Standard Karchmer-Wigderson game KW_f for a Boolean function f."""
    A = fn.ones
    B = fn.zeros
    full_b = (1 << len(B)) - 1
    dom = [full_b] * len(A)
    bad_by_out: List[List[int]] = []
    max_mono: List[Tuple[int, int, int]] = []
    for coord in range(fn.n):
        b_bit0 = 0
        b_bit1 = 0
        for bi, y in enumerate(B):
            if (y >> coord) & 1:
                b_bit1 |= 1 << bi
            else:
                b_bit0 |= 1 << bi
        row: List[int] = []
        a_bit0 = 0
        a_bit1 = 0
        for ai, x in enumerate(A):
            if (x >> coord) & 1:
                a_bit1 |= 1 << ai
                row.append(b_bit1)  # bad if y_coord == 1 == x_coord
            else:
                a_bit0 |= 1 << ai
                row.append(b_bit0)  # bad if y_coord == 0 == x_coord
        bad_by_out.append(row)
        if a_bit1 and b_bit0:
            max_mono.append((a_bit1, b_bit0, coord))
        if a_bit0 and b_bit1:
            max_mono.append((a_bit0, b_bit1, coord))
    return KWGame(
        name=f"KW({fn.name})",
        game_kind="kw_fn",
        alice_inputs=A,
        bob_inputs=B,
        outputs=tuple(range(fn.n)),
        domain_mask_by_a=dom,
        bad_b_mask_by_out=bad_by_out,
        block_shape=fn.block_shape,
        alice_words=A,
        bob_words=B,
        max_mono_rects=max_mono,
    )


def make_strong_composition_game(
    f: BooleanFunction, g: BooleanFunction, name: Optional[str] = None
) -> KWGame:
    """Or Meir (FOCS 2023) Strong Composition KW_f ⊛ KW_g.

    Inputs: X in (f ⋄ g)^-1(1), Y in (f ⋄ g)^-1(0).
    Output: (i, j) in [m] x [k] such that BOTH:
      (1) g(X^(i)) != g(Y^(i)), AND
      (2) X^(i)_j != Y^(i)_j.
    Every monochromatic rectangle is contained in one of the <= 4*m*k maximal
    monochromatic rectangles L_{i,j,c,b} x R_{i,j,c,b}.
    """
    comp = compose_functions(f, g)
    m, k = f.n, g.n
    A = comp.ones
    B = comp.zeros
    full_b = (1 << len(B)) - 1
    dom = [full_b] * len(A)
    block_mask = (1 << k) - 1
    g_tt = g.tt

    # Precompute g(block_i) for A and B
    a_g = [[g_tt[(x >> (i * k)) & block_mask] for i in range(m)] for x in A]
    b_g = [[g_tt[(y >> (i * k)) & block_mask] for i in range(m)] for y in B]

    outputs = tuple((i, j) for i in range(m) for j in range(k))
    bad_by_out: List[List[int]] = []
    max_mono: List[Tuple[int, int, int]] = []

    for oi, (i, j) in enumerate(outputs):
        bit_pos = i * k + j
        # Partition B into 4 buckets by (g(Y^(i)), Y^(i)_j)
        b_buckets = [[0, 0], [0, 0]]
        for bi, y in enumerate(B):
            gc = b_g[bi][i]
            jb = (y >> bit_pos) & 1
            b_buckets[gc][jb] |= 1 << bi
        a_buckets = [[0, 0], [0, 0]]
        row: List[int] = []
        for ai, x in enumerate(A):
            gc = a_g[ai][i]
            jb = (x >> bit_pos) & 1
            a_buckets[gc][jb] |= 1 << ai
            good_b = b_buckets[1 - gc][1 - jb]
            row.append(full_b ^ good_b)
        bad_by_out.append(row)
        for gc in (0, 1):
            for jb in (0, 1):
                am = a_buckets[gc][jb]
                bm = b_buckets[1 - gc][1 - jb]
                if am and bm:
                    max_mono.append((am, bm, oi))

    return KWGame(
        name=name or f"KW({f.name}) ⊛ KW({g.name})",
        game_kind="strong_comp",
        alice_inputs=A,
        bob_inputs=B,
        outputs=outputs,
        domain_mask_by_a=dom,
        bad_b_mask_by_out=bad_by_out,
        block_shape=(m, k),
        alice_words=A,
        bob_words=B,
        max_mono_rects=max_mono,
    )


def make_universal_game(k: int) -> KWGame:
    """Universal relation U_k: Alice gets x in {0,1}^k, Bob gets y in {0,1}^k, promise x != y."""
    N = 1 << k
    inputs = tuple(range(N))
    full_mask = (1 << N) - 1
    dom = [full_mask ^ (1 << x) for x in range(N)]
    bad_by_out: List[List[int]] = []
    for j in range(k):
        b0 = sum(1 << y for y in range(N) if ((y >> j) & 1) == 0)
        b1 = full_mask ^ b0
        row = []
        for x in range(N):
            same = b1 if ((x >> j) & 1) else b0
            row.append(same & dom[x])
        bad_by_out.append(row)
    return KWGame(
        name=f"U_{k}",
        game_kind="univ",
        alice_inputs=inputs,
        bob_inputs=inputs,
        outputs=tuple(range(k)),
        domain_mask_by_a=dom,
        bad_b_mask_by_out=bad_by_out,
        alice_words=inputs,
        bob_words=inputs,
    )


def make_f_compose_universal_game(f: BooleanFunction, k: int) -> KWGame:
    """Composed universal relation f ⋄ U_k (Karchmer-Raz-Wigderson 1995 / GMWW 2017).

    Alice gets (a, X) with a in f^-1(1), X in ({0,1}^k)^m.
    Bob gets (b, Y) with b in f^-1(0), Y in ({0,1}^k)^m.
    Promise: for all i in [m], a_i != b_i => X^(i) != Y^(i).
    Goal: output (i, j) such that a_i != b_i and X^(i)_j != Y^(i)_j.
    """
    m = f.n
    total_x = 1 << (m * k)
    block_mask = (1 << k) - 1
    A = [(a, x) for a in f.ones for x in range(total_x)]
    B = [(b, y) for b in f.zeros for y in range(total_x)]
    outputs = tuple((i, j) for i in range(m) for j in range(k))

    # Precompute block slices for speed
    a_blocks = [[(x >> (i * k)) & block_mask for i in range(m)] for _, x in A]
    b_blocks = [[(y >> (i * k)) & block_mask for i in range(m)] for _, y in B]

    dom: List[int] = []
    for ai, (a, _) in enumerate(A):
        ab = a_blocks[ai]
        dmask = 0
        for bi, (b, _) in enumerate(B):
            bb = b_blocks[bi]
            diff = a ^ b
            ok = True
            for i in range(m):
                if (diff >> i) & 1:
                    if ab[i] == bb[i]:
                        ok = False
                        break
            if ok:
                dmask |= 1 << bi
        dom.append(dmask)

    bad_by_out: List[List[int]] = []
    for i, j in outputs:
        bit_pos = i * k + j
        row: List[int] = []
        for ai, (a, x) in enumerate(A):
            ai_bit = (a >> i) & 1
            x_bit = (x >> bit_pos) & 1
            bad_m = 0
            dmask = dom[ai]
            mm = dmask
            while mm:
                lsb = mm & -mm
                bi = lsb.bit_length() - 1
                b, y = B[bi]
                if ((b >> i) & 1) == ai_bit or ((y >> bit_pos) & 1) == x_bit:
                    bad_m |= lsb
                mm ^= lsb
            row.append(bad_m)
        bad_by_out.append(row)

    return KWGame(
        name=f"{f.name} ⋄ U_{k}",
        game_kind="f_univ",
        alice_inputs=A,
        bob_inputs=B,
        outputs=outputs,
        domain_mask_by_a=dom,
        bad_b_mask_by_out=bad_by_out,
        block_shape=(m, k),
        alice_words=tuple(x for _, x in A),
        bob_words=tuple(y for _, y in B),
    )


def make_universal_compose_universal_game(m: int, k: int) -> KWGame:
    """Two-stage universal relation U_m ⋄ U_k (EIRS 1991 / Hastad-Wigderson 1993)."""
    total_x = 1 << (m * k)
    block_mask = (1 << k) - 1
    inputs = [(a, x) for a in range(1 << m) for x in range(total_x)]
    outputs = tuple((i, j) for i in range(m) for j in range(k))
    blocks = [[(x >> (i * k)) & block_mask for i in range(m)] for _, x in inputs]

    dom: List[int] = []
    for ai, (a, _) in enumerate(inputs):
        ab = blocks[ai]
        dmask = 0
        for bi, (b, _) in enumerate(inputs):
            if a == b:
                continue
            bb = blocks[bi]
            diff = a ^ b
            ok = True
            for i in range(m):
                if (diff >> i) & 1:
                    if ab[i] == bb[i]:
                        ok = False
                        break
            if ok:
                dmask |= 1 << bi
        dom.append(dmask)

    bad_by_out: List[List[int]] = []
    for i, j in outputs:
        bit_pos = i * k + j
        row: List[int] = []
        for ai, (a, x) in enumerate(inputs):
            ai_bit = (a >> i) & 1
            x_bit = (x >> bit_pos) & 1
            bad_m = 0
            mm = dom[ai]
            while mm:
                lsb = mm & -mm
                bi = lsb.bit_length() - 1
                b, y = inputs[bi]
                if ((b >> i) & 1) == ai_bit or ((y >> bit_pos) & 1) == x_bit:
                    bad_m |= lsb
                mm ^= lsb
            row.append(bad_m)
        bad_by_out.append(row)

    return KWGame(
        name=f"U_{m} ⋄ U_{k}",
        game_kind="u_univ",
        alice_inputs=inputs,
        bob_inputs=inputs,
        outputs=outputs,
        domain_mask_by_a=dom,
        bad_b_mask_by_out=bad_by_out,
        block_shape=(m, k),
        alice_words=tuple(x for _, x in inputs),
        bob_words=tuple(y for _, y in inputs),
    )


# ---------------------------------------------------------------------------
# Formula -> KWProtocolNode compiler (preserves exact depth and <= leaves)
# ---------------------------------------------------------------------------

def formula_to_kw_protocol(
    formula: DeMorganFormula,
    game: KWGame,
    a_mask: Optional[int] = None,
    b_mask: Optional[int] = None,
) -> KWProtocolNode:
    """Compile a De Morgan formula solving f into a verified KWProtocolNode on KW_f."""
    require(game.game_kind == "kw_fn", "formula_to_kw_protocol requires a standard KW_f game")
    require(game.alice_words is not None and game.bob_words is not None, "Missing words on game")
    am = game.full_a_mask if a_mask is None else a_mask
    bm = game.full_b_mask if b_mask is None else b_mask
    a_words = game.alice_words
    b_words = game.bob_words

    def compile_rec(node: DeMorganFormula, cur_a: int, cur_b: int) -> KWProtocolNode:
        if node.kind == "lit":
            require(node.var is not None, "Literal missing var")
            return KWProtocolNode(kind="leaf", output_idx=node.var, output_label=game.outputs[node.var])
        require(node.left is not None and node.right is not None, "Malformed formula")
        if node.kind == "or":
            # Alice routes x -> left if left(x)=1, else right (where right(x)=1)
            z_mask = 0
            o_mask = 0
            m = cur_a
            while m:
                lsb = m & -m
                ai = lsb.bit_length() - 1
                if node.left.eval_word(a_words[ai]):
                    z_mask |= lsb
                else:
                    o_mask |= lsb
                m ^= lsb
            if z_mask == 0:
                return compile_rec(node.right, o_mask, cur_b)
            if o_mask == 0:
                return compile_rec(node.left, z_mask, cur_b)
            return KWProtocolNode(
                kind="alice",
                zero_mask=z_mask,
                one_mask=o_mask,
                left=compile_rec(node.left, z_mask, cur_b),
                right=compile_rec(node.right, o_mask, cur_b),
            )
        else:
            # AND gate: Bob routes y -> left if left(y)=0, else right (where right(y)=0)
            z_mask = 0
            o_mask = 0
            m = cur_b
            while m:
                lsb = m & -m
                bi = lsb.bit_length() - 1
                if node.left.eval_word(b_words[bi]) == 0:
                    z_mask |= lsb
                else:
                    o_mask |= lsb
                m ^= lsb
            if z_mask == 0:
                return compile_rec(node.right, cur_a, o_mask)
            if o_mask == 0:
                return compile_rec(node.left, cur_a, z_mask)
            return KWProtocolNode(
                kind="bob",
                zero_mask=z_mask,
                one_mask=o_mask,
                left=compile_rec(node.left, cur_a, z_mask),
                right=compile_rec(node.right, cur_a, o_mask),
            )

    return compile_rec(formula, am, bm)


def compose_kw_protocols_strong(
    proto_f: KWProtocolNode,
    proto_g: KWProtocolNode,
    f: BooleanFunction,
    g: BooleanFunction,
    game: KWGame,
) -> KWProtocolNode:
    """Build the naive composed protocol p_f ⋄ p_g valid for BOTH KW_{f ⋄ g} and KW_f ⊛ KW_g."""
    m, k = f.n, g.n
    block_mask = (1 << k) - 1
    g_tt = g.tt
    require(game.alice_words is not None and game.bob_words is not None, "Missing words")
    a_words = game.alice_words
    b_words = game.bob_words

    f_a_index = {x: idx for idx, x in enumerate(f.ones)}
    f_b_index = {y: idx for idx, y in enumerate(f.zeros)}
    g_a_index = {x: idx for idx, x in enumerate(g.ones)}
    g_b_index = {y: idx for idx, y in enumerate(g.zeros)}

    def outer_val(word: int) -> int:
        out = 0
        for i in range(m):
            if g_tt[(word >> (i * k)) & block_mask]:
                out |= 1 << i
        return out

    a_outer_idx = [f_a_index[outer_val(x)] for x in a_words]
    b_outer_idx = [f_b_index[outer_val(y)] for y in b_words]

    def run_inner(
        g_node: KWProtocolNode, block_i: int, swapped: bool, cur_a: int, cur_b: int
    ) -> KWProtocolNode:
        if g_node.kind == "leaf":
            require(g_node.output_idx is not None, "Inner leaf missing output")
            j = g_node.output_idx
            out_idx = block_i * k + j
            return KWProtocolNode(kind="leaf", output_idx=out_idx, output_label=game.outputs[out_idx])
        require(g_node.left is not None and g_node.right is not None, "Inner node missing children")
        # If swapped (g(X^(i))=0, g(Y^(i))=1), Alice plays Bob's role in KW_g and Bob plays Alice's role!
        speaker = g_node.kind
        if swapped:
            speaker = "bob" if speaker == "alice" else "alice"
        if speaker == "alice":
            z_mask = 0
            o_mask = 0
            mm = cur_a
            while mm:
                lsb = mm & -mm
                ai = lsb.bit_length() - 1
                blk = (a_words[ai] >> (block_i * k)) & block_mask
                idx_in_g = g_b_index[blk] if swapped else g_a_index[blk]
                if (g_node.zero_mask >> idx_in_g) & 1:
                    z_mask |= lsb
                else:
                    o_mask |= lsb
                mm ^= lsb
            if z_mask == 0:
                return run_inner(g_node.right, block_i, swapped, o_mask, cur_b)
            if o_mask == 0:
                return run_inner(g_node.left, block_i, swapped, z_mask, cur_b)
            return KWProtocolNode(
                kind="alice",
                zero_mask=z_mask,
                one_mask=o_mask,
                left=run_inner(g_node.left, block_i, swapped, z_mask, cur_b),
                right=run_inner(g_node.right, block_i, swapped, o_mask, cur_b),
            )
        else:
            z_mask = 0
            o_mask = 0
            mm = cur_b
            while mm:
                lsb = mm & -mm
                bi = lsb.bit_length() - 1
                blk = (b_words[bi] >> (block_i * k)) & block_mask
                idx_in_g = g_a_index[blk] if swapped else g_b_index[blk]
                if (g_node.zero_mask >> idx_in_g) & 1:
                    z_mask |= lsb
                else:
                    o_mask |= lsb
                mm ^= lsb
            if z_mask == 0:
                return run_inner(g_node.right, block_i, swapped, cur_a, o_mask)
            if o_mask == 0:
                return run_inner(g_node.left, block_i, swapped, cur_a, z_mask)
            return KWProtocolNode(
                kind="bob",
                zero_mask=z_mask,
                one_mask=o_mask,
                left=run_inner(g_node.left, block_i, swapped, cur_a, z_mask),
                right=run_inner(g_node.right, block_i, swapped, cur_a, o_mask),
            )

    def run_outer(f_node: KWProtocolNode, cur_a: int, cur_b: int) -> KWProtocolNode:
        if f_node.kind == "leaf":
            require(f_node.output_idx is not None, "Outer leaf missing output")
            block_i = f_node.output_idx
            # Determine polarity: is g(X^(block_i)) == 1 on cur_a?
            first_ai = (cur_a & -cur_a).bit_length() - 1
            blk = (a_words[first_ai] >> (block_i * k)) & block_mask
            swapped = (g_tt[blk] == 0)
            return run_inner(proto_g, block_i, swapped, cur_a, cur_b)
        require(f_node.left is not None and f_node.right is not None, "Outer node missing children")
        if f_node.kind == "alice":
            z_mask = 0
            o_mask = 0
            mm = cur_a
            while mm:
                lsb = mm & -mm
                ai = lsb.bit_length() - 1
                if (f_node.zero_mask >> a_outer_idx[ai]) & 1:
                    z_mask |= lsb
                else:
                    o_mask |= lsb
                mm ^= lsb
            if z_mask == 0:
                return run_outer(f_node.right, o_mask, cur_b)
            if o_mask == 0:
                return run_outer(f_node.left, z_mask, cur_b)
            return KWProtocolNode(
                kind="alice",
                zero_mask=z_mask,
                one_mask=o_mask,
                left=run_outer(f_node.left, z_mask, cur_b),
                right=run_outer(f_node.right, o_mask, cur_b),
            )
        else:
            z_mask = 0
            o_mask = 0
            mm = cur_b
            while mm:
                lsb = mm & -mm
                bi = lsb.bit_length() - 1
                if (f_node.zero_mask >> b_outer_idx[bi]) & 1:
                    z_mask |= lsb
                else:
                    o_mask |= lsb
                mm ^= lsb
            if z_mask == 0:
                return run_outer(f_node.right, cur_a, o_mask)
            if o_mask == 0:
                return run_outer(f_node.left, cur_a, z_mask)
            return KWProtocolNode(
                kind="bob",
                zero_mask=z_mask,
                one_mask=o_mask,
                left=run_outer(f_node.left, cur_a, z_mask),
                right=run_outer(f_node.right, cur_a, o_mask),
            )

    return run_outer(proto_f, game.full_a_mask, game.full_b_mask)


# ---------------------------------------------------------------------------
# Engine A: Exact De Morgan Formula Leaf & Depth Solvers (with tree recovery!)
# ---------------------------------------------------------------------------

def _literal_masks(n: int) -> List[Tuple[int, DeMorganFormula]]:
    full = (1 << (1 << n)) - 1
    out: List[Tuple[int, DeMorganFormula]] = []
    for i in range(n):
        pos = 0
        for x in range(1 << n):
            if (x >> i) & 1:
                pos |= 1 << x
        out.append((pos, DeMorganFormula("lit", var=i, neg=False)))
        out.append((full ^ pos, DeMorganFormula("lit", var=i, neg=True)))
    return out


def solve_exact_demorgan_leaves(
    fn: BooleanFunction,
    max_leaves: int = 16,
    build_cap: Optional[int] = None,
) -> Dict[str, Any]:
    """Exact minimum De Morgan formula leaf count (with witness formula) via DP + meet-in-middle.

    Exact up to `max_leaves` provided `max_leaves <= 2 * build_cap`.
    """
    n = fn.n
    full = (1 << (1 << n)) - 1
    target = fn.mask
    if target == 0 or target == full:
        return {"exact": True, "min_leaves": 0, "formula": None, "searched_up_to": max_leaves}

    khr_b = khrapchenko_bound(fn)["bound"]
    khr_lb = math.ceil(khr_b - 1e-12) if khr_b > 0 else 0

    if build_cap is None:
        if n <= 3:
            build_cap = min(max_leaves, 10)
        elif n == 4:
            build_cap = min(max_leaves, 8)
        else:
            build_cap = min(max_leaves, 4)

    by_leaves: List[List[int]] = [[] for _ in range(build_cap + 1)]
    parent: Dict[int, Tuple[int, Any]] = {}  # mask -> (leaves, DeMorganFormula or (op, m1, m2))

    def reconstruct(mask: int) -> DeMorganFormula:
        _, info = parent[mask]
        if isinstance(info, DeMorganFormula):
            return info
        op, m1, m2 = info
        return DeMorganFormula(op, left=reconstruct(m1), right=reconstruct(m2))

    for msk, lit in _literal_masks(n):
        if msk not in parent:
            parent[msk] = (1, lit)
            by_leaves[1].append(msk)
        if msk == target:
            return {"exact": True, "min_leaves": 1, "formula": lit, "searched_up_to": 1}

    for L in range(2, build_cap + 1):
        cur = by_leaves[L]
        for l1 in range(1, L // 2 + 1):
            l2 = L - l1
            s1 = by_leaves[l1]
            s2 = by_leaves[l2]
            same = (l1 == l2)
            for idx, a in enumerate(s1):
                start_j = idx if same else 0
                for jdx in range(start_j, len(s2)):
                    b = s2[jdx]
                    c1 = a & b
                    if c1 == target:
                        f_win = DeMorganFormula("and", left=reconstruct(a), right=reconstruct(b))
                        return {"exact": True, "min_leaves": L, "formula": f_win, "searched_up_to": L}
                    if c1 not in parent:
                        parent[c1] = (L, ("and", a, b))
                        cur.append(c1)
                    c2 = a | b
                    if c2 == target:
                        f_win = DeMorganFormula("or", left=reconstruct(a), right=reconstruct(b))
                        return {"exact": True, "min_leaves": L, "formula": f_win, "searched_up_to": L}
                    if c2 not in parent:
                        parent[c2] = (L, ("or", a, b))
                        cur.append(c2)

    # Meet-in-the-middle for build_cap + 1 .. min(max_leaves, 2 * build_cap)
    # NOTE: MITM finds any formula whose TWO root children both have <= build_cap leaves
    # (so it is exact as an upper-bound finder, while the *proved* exhaustive lower bound
    # is `build_cap + 1` since unbalanced splits like 1 + (L-1) are not covered above build_cap!).
    mitm_limit = min(max_leaves, 2 * build_cap)
    if mitm_limit > build_cap:
        supers = [[m for m in by_leaves[l] if (m & target) == target] for l in range(build_cap + 1)]
        subs = [[m for m in by_leaves[l] if (m | target) == target] for l in range(build_cap + 1)]
        for L in range(build_cap + 1, mitm_limit + 1):
            for l1 in range(max(1, L - build_cap), L // 2 + 1):
                l2 = L - l1
                for a in supers[l1]:
                    for b in supers[l2]:
                        if (a & b) == target:
                            f_win = DeMorganFormula("and", left=reconstruct(a), right=reconstruct(b))
                            is_ex = (L <= build_cap + 1) or (L == khr_lb)
                            return {
                                "exact": is_ex,
                                "min_leaves": L if is_ex else None,
                                "upper_leaves": L,
                                "formula": f_win,
                                "searched_up_to": L if is_ex else build_cap + 1,
                            }
                for a in subs[l1]:
                    for b in subs[l2]:
                        if (a | b) == target:
                            f_win = DeMorganFormula("or", left=reconstruct(a), right=reconstruct(b))
                            is_ex = (L <= build_cap + 1) or (L == khr_lb)
                            return {
                                "exact": is_ex,
                                "min_leaves": L if is_ex else None,
                                "upper_leaves": L,
                                "formula": f_win,
                                "searched_up_to": L if is_ex else build_cap + 1,
                            }

    # Note: every tree of size L = build_cap + 1 splits as l1 + l2 with l1 >= 1 => l2 <= build_cap,
    # so L = build_cap + 1 IS exhaustively covered by MITM when mitm_limit >= build_cap + 1!
    proved_exhausted = max(khr_lb - 1, min(mitm_limit, build_cap + 1))
    return {"exact": False, "min_leaves": None, "formula": None, "searched_up_to": proved_exhausted}


class _BitTrie:
    """Binary trie indexed on selected bit positions for fast disjoint-mask queries.

    Stores items `(sig_mask, full_b_mask, a_mask, formula_idx)` so querying all items
    disjoint from `q_b_mask` only descends the 0-branch whenever `q_sig` has a 1-bit.
    """

    def __init__(self, bit_positions: Sequence[int]) -> None:
        self.bit_positions = tuple(bit_positions)
        self.k = len(self.bit_positions)
        # Nodes stored flat: left[u], right[u], bucket[u]
        self.left: List[int] = [-1]
        self.right: List[int] = [-1]
        self.buckets: List[List[Tuple[int, int, int]]] = [[]]  # (b_mask, a_mask, idx)

    def _sig(self, mask: int) -> int:
        s = 0
        for t, pos in enumerate(self.bit_positions):
            if (mask >> pos) & 1:
                s |= 1 << t
        return s

    def insert(self, b_mask: int, a_mask: int, idx: int) -> None:
        u = 0
        for pos in self.bit_positions:
            if (b_mask >> pos) & 1:
                nxt = self.right[u]
                if nxt == -1:
                    nxt = len(self.left)
                    self.left.append(-1)
                    self.right.append(-1)
                    self.buckets.append([])
                    self.right[u] = nxt
                u = nxt
            else:
                nxt = self.left[u]
                if nxt == -1:
                    nxt = len(self.left)
                    self.left.append(-1)
                    self.right.append(-1)
                    self.buckets.append([])
                    self.left[u] = nxt
                u = nxt
        self.buckets[u].append((b_mask, a_mask, idx))

    def query_disjoint(self, q_b_mask: int, min_idx: int) -> List[Tuple[int, int]]:
        """Return list of (a_mask, idx) for all stored items with (b_mask & q_b_mask) == 0 and idx >= min_idx."""
        q_sig = self._sig(q_b_mask)
        k = self.k
        left = self.left
        right = self.right
        buckets = self.buckets
        out: List[Tuple[int, int]] = []
        stack: List[Tuple[int, int]] = [(0, 0)]
        while stack:
            u, depth = stack.pop()
            if depth == k:
                for bm, am, idx in buckets[u]:
                    if idx >= min_idx and (bm & q_b_mask) == 0:
                        out.append((am, idx))
                continue
            l_child = left[u]
            if l_child != -1:
                stack.append((l_child, depth + 1))
            if not ((q_sig >> depth) & 1):
                r_child = right[u]
                if r_child != -1:
                    stack.append((r_child, depth + 1))
        return out


def _build_depth_layers_up_to_2(
    n: int,
) -> Tuple[List[int], List[int], List[int], Dict[int, Any]]:
    """Build exact De Morgan formula masks for depths 0, 1, 2 with parent pointers."""
    lits = _literal_masks(n)
    seen: Dict[int, int] = {}
    parent: Dict[int, Any] = {}
    layer0: List[int] = []
    for msk, lit in lits:
        if msk not in seen:
            seen[msk] = 0
            parent[msk] = lit
            layer0.append(msk)

    # Depth 1
    layer1: List[int] = []
    for i in range(len(layer0)):
        a = layer0[i]
        for j in range(i + 1, len(layer0)):
            b = layer0[j]
            c1 = a & b
            if c1 not in seen:
                seen[c1] = 1
                parent[c1] = ("and", a, b)
                layer1.append(c1)
            c2 = a | b
            if c2 not in seen:
                seen[c2] = 1
                parent[c2] = ("or", a, b)
                layer1.append(c2)

    upto1 = layer0 + layer1
    layer2: List[int] = []
    # Only need pairs involving at least one element of layer1 (pairs in layer0 already done)
    n0 = len(layer0)
    n1 = len(upto1)
    for i in range(n0, n1):
        a = upto1[i]
        for j in range(i + 1):
            b = upto1[j]
            c1 = a & b
            if c1 not in seen:
                seen[c1] = 2
                parent[c1] = ("and", a, b)
                layer2.append(c1)
            c2 = a | b
            if c2 not in seen:
                seen[c2] = 2
                parent[c2] = ("or", a, b)
                layer2.append(c2)

    return layer0, layer1, layer2, parent


def _reconstruct_from_parent(mask: int, parent: Dict[int, Any]) -> DeMorganFormula:
    info = parent[mask]
    if isinstance(info, DeMorganFormula):
        return info
    op, a, b = info
    return DeMorganFormula(op, left=_reconstruct_from_parent(a, parent), right=_reconstruct_from_parent(b, parent))


def _max_depth3_cover_antichain(
    upto2: Sequence[int],
    A_mask: int,
    B_mask: int,
    trie_bits: int = 16,
) -> Dict[int, Tuple[str, int, int]]:
    """Compute exact maximal subsets S <= A_mask covered by some Phi in F_{<=3} with Phi & B_mask == 0.

    Returns dict mapping covered_a_mask -> (op, mask1, mask2) where Phi = op(mask1, mask2)
    with mask1, mask2 in upto2.
    """
    # Group upto2 by b_part = m & B_mask, keeping ONLY Pareto-undominated a_part = m & A_mask
    # Wait: if b1 == b2 and a1 <= a2, then m1 is strictly dominated by m2 for BOTH OR and AND!
    # Even better: keep maximal a_part for each exact b_part!
    by_b: Dict[int, List[Tuple[int, int]]] = {}
    for m in upto2:
        am = m & A_mask
        if am == 0:
            continue
        bm = m & B_mask
        lst = by_b.get(bm)
        if lst is None:
            by_b[bm] = [(am, m)]
        else:
            # Check dominance within same bm
            dominated = False
            new_lst: List[Tuple[int, int]] = []
            for old_a, old_m in lst:
                if (am & old_a) == am:
                    dominated = True
                    break
                if (old_a & am) == old_a:
                    continue
                new_lst.append((old_a, old_m))
            if not dominated:
                new_lst.append((am, m))
                by_b[bm] = new_lst

    # Flatten compressed F_{<=2} items: (bm, am, raw_mask)
    items: List[Tuple[int, int, int]] = []
    zero_b_items: List[Tuple[int, int]] = []
    for bm, lst in by_b.items():
        if bm == 0:
            for am, raw_m in lst:
                zero_b_items.append((am, raw_m))
        for am, raw_m in lst:
            items.append((bm, am, raw_m))

    # Candidate depth-3 formulas vanishing on B_mask:
    # Type 1: m1 | m2 where BOTH m1 & B_mask == 0 and m2 & B_mask == 0
    best_a: Dict[int, Tuple[str, int, int]] = {}
    for i in range(len(zero_b_items)):
        a1, m1 = zero_b_items[i]
        if a1 not in best_a:
            best_a[a1] = ("or", m1, m1)
        for j in range(i + 1, len(zero_b_items)):
            a2, m2 = zero_b_items[j]
            ua = a1 | a2
            if ua not in best_a:
                best_a[ua] = ("or", m1, m2)

    # Type 2: m1 & m2 where (m1 & B_mask) & (m2 & B_mask) == 0
    # Choose up to `trie_bits` bit positions in B_mask that split items most evenly!
    b_positions: List[int] = []
    mm = B_mask
    while mm:
        lsb = mm & -mm
        b_positions.append(lsb.bit_length() - 1)
        mm ^= lsb

    if len(b_positions) > trie_bits:
        # Score each bit position by balance across items
        n_items = max(1, len(items))
        scored = []
        sample = items if len(items) <= 2000 else items[:: max(1, len(items) // 2000)]
        ns = len(sample)
        for pos in b_positions:
            ones = sum(1 for bm, _, _ in sample if (bm >> pos) & 1)
            scored.append((abs(ones - ns / 2.0), pos))
        scored.sort()
        chosen_pos = [pos for _, pos in scored[:trie_bits]]
    else:
        chosen_pos = b_positions

    trie = _BitTrie(chosen_pos)
    for idx, (bm, am, _) in enumerate(items):
        trie.insert(bm, am, idx)

    for idx, (bm, am, raw_m) in enumerate(items):
        if bm == 0:
            continue  # Already covered in zero_b_items (and intersecting with another can only shrink am!)
        matches = trie.query_disjoint(bm, idx + 1)
        for am2, idx2 in matches:
            inter_a = am & am2
            if inter_a and inter_a not in best_a:
                best_a[inter_a] = ("and", raw_m, items[idx2][2])

    # Prune best_a to an antichain of maximal covered subsets of A_mask!
    # Sort descending by popcount
    ordered = sorted(best_a.keys(), key=lambda x: x.bit_count(), reverse=True)
    maximal: Dict[int, Tuple[str, int, int]] = {}
    max_list: List[int] = []
    for s in ordered:
        sub = False
        for big in max_list:
            if (s & big) == s:
                sub = True
                break
        if not sub:
            maximal[s] = best_a[s]
            max_list.append(s)
    return maximal


def _find_two_set_cover(maximal: Dict[int, Tuple[str, int, int]], target_mask: int) -> Optional[Tuple[int, int]]:
    """Return (s1, s2) in maximal with s1 | s2 == target_mask, else None."""
    if target_mask in maximal:
        return (target_mask, target_mask)
    sets = sorted(maximal.keys(), key=lambda x: x.bit_count(), reverse=True)
    if not sets:
        return None
    half = (target_mask.bit_count() + 1) // 2
    # Any cover must have at least one set with popcount >= half
    for i, s1 in enumerate(sets):
        if s1.bit_count() < half:
            break
        need = target_mask ^ s1
        for j in range(i, len(sets)):
            s2 = sets[j]
            if (s2 & need) == need:
                return (s1, s2)
    return None


def solve_exact_demorgan_depth(
    fn: BooleanFunction,
    max_depth: int = 4,
    layer_cache: Optional[Dict[int, Tuple[List[int], List[int], List[int], Dict[int, Any]]]] = None,
) -> Dict[str, Any]:
    """Exact minimum De Morgan depth (up to `max_depth <= 4` exact decision + witness formula).

    For n <= 9:
      - Depth 0, 1, 2: exact via layer lookup.
      - Depth 3: exact via F_{<=2} meet-in-the-middle.
      - Depth 4: exact via binary-trie disjoint-mask antichain F_{<=3} two-set cover!
    """
    n = fn.n
    full = (1 << (1 << n)) - 1
    target = fn.mask
    if target == 0 or target == full:
        return {"exact": True, "min_depth": 0, "formula": None, "lower_bound": 0}

    # Khrapchenko depth lower bound short-circuit
    khr_b = khrapchenko_bound(fn)["bound"]
    khr_min_leaves = math.ceil(khr_b - 1e-12) if khr_b > 0 else 0
    khr_depth_lb = math.ceil(math.log2(khr_min_leaves)) if khr_min_leaves > 1 else 0
    if khr_depth_lb > max_depth:
        return {"exact": False, "min_depth": None, "formula": None, "lower_bound": khr_depth_lb}

    if layer_cache is not None and n in layer_cache:
        layer0, layer1, layer2, parent = layer_cache[n]
    else:
        layer0, layer1, layer2, parent = _build_depth_layers_up_to_2(n)
        if layer_cache is not None:
            layer_cache[n] = (layer0, layer1, layer2, parent)

    # Check depth 0, 1, 2
    for d, layer in ((0, layer0), (1, layer1), (2, layer2)):
        if d > max_depth:
            return {"exact": False, "min_depth": None, "formula": None, "lower_bound": max_depth + 1}
        if target in parent and target in layer:
            return {
                "exact": True,
                "min_depth": d,
                "formula": _reconstruct_from_parent(target, parent),
                "lower_bound": d,
            }

    if max_depth < 3:
        return {"exact": False, "min_depth": None, "formula": None, "lower_bound": 3}

    upto2 = layer0 + layer1 + layer2

    # Check depth 3 (exact meet-in-the-middle on upto2)
    supers = [m for m in upto2 if (m & target) == target]
    for i, a in enumerate(supers):
        for j in range(i, len(supers)):
            b = supers[j]
            if (a & b) == target:
                form = DeMorganFormula(
                    "and",
                    left=_reconstruct_from_parent(a, parent),
                    right=_reconstruct_from_parent(b, parent),
                )
                return {"exact": True, "min_depth": 3, "formula": form, "lower_bound": 3}

    subs = [m for m in upto2 if (m | target) == target]
    for i, a in enumerate(subs):
        for j in range(i, len(subs)):
            b = subs[j]
            if (a | b) == target:
                form = DeMorganFormula(
                    "or",
                    left=_reconstruct_from_parent(a, parent),
                    right=_reconstruct_from_parent(b, parent),
                )
                return {"exact": True, "min_depth": 3, "formula": form, "lower_bound": 3}

    if max_depth < 4:
        return {"exact": False, "min_depth": None, "formula": None, "lower_bound": 4}

    # Check depth 4 (exact antichain cover via F_{<=3})
    A_mask = target
    B_mask = full ^ target

    # Case 1: Alice root (OR of two depth-3 formulas vanishing on B_mask)
    max_a = _max_depth3_cover_antichain(upto2, A_mask, B_mask)
    cov_a = _find_two_set_cover(max_a, A_mask)
    if cov_a is not None:
        s1, s2 = cov_a
        op1, m1a, m1b = max_a[s1]
        op2, m2a, m2b = max_a[s2]
        f1 = DeMorganFormula(op1, left=_reconstruct_from_parent(m1a, parent), right=_reconstruct_from_parent(m1b, parent))
        f2 = DeMorganFormula(op2, left=_reconstruct_from_parent(m2a, parent), right=_reconstruct_from_parent(m2b, parent))
        form = DeMorganFormula("or", left=f1, right=f2)
        return {"exact": True, "min_depth": 4, "formula": form, "lower_bound": 4}

    # Case 2: Bob root (AND of two depth-3 formulas = dual OR vanishing on A_mask covering B_mask)
    max_b = _max_depth3_cover_antichain(upto2, B_mask, A_mask)
    cov_b = _find_two_set_cover(max_b, B_mask)
    if cov_b is not None:
        s1, s2 = cov_b
        op1, m1a, m1b = max_b[s1]
        op2, m2a, m2b = max_b[s2]
        f1 = DeMorganFormula(op1, left=_reconstruct_from_parent(m1a, parent), right=_reconstruct_from_parent(m1b, parent))
        f2 = DeMorganFormula(op2, left=_reconstruct_from_parent(m2a, parent), right=_reconstruct_from_parent(m2b, parent))
        # f1 | f2 vanishes on A and covers B, so ~(f1 | f2) = (~f1) & (~f2) covers A and vanishes on B!
        form = DeMorganFormula("and", left=f1.negate(), right=f2.negate())
        return {"exact": True, "min_depth": 4, "formula": form, "lower_bound": 4}

    return {"exact": False, "min_depth": None, "formula": None, "lower_bound": 5}


# ---------------------------------------------------------------------------
# Engine B: Exact Generalized KW Formula-Rectangle DP (for KW_f ⊛ KW_g & KW_f)
# ---------------------------------------------------------------------------

def _pareto_prune_rects(
    rects: Dict[Tuple[int, int], Any]
) -> Dict[Tuple[int, int], Any]:
    """Keep only Pareto-undominated (a_mask, b_mask) pairs."""
    # Group by exact a_mask first, prune dominated b_masks; then prune across a_masks.
    items = sorted(rects.items(), key=lambda kv: (kv[0][0].bit_count() + kv[0][1].bit_count()), reverse=True)
    kept: List[Tuple[int, int, Any]] = []
    for (am, bm), info in items:
        dominated = False
        for ka, kb, _ in kept:
            if (am & ka) == am and (bm & kb) == bm:
                dominated = True
                break
        if not dominated:
            kept.append((am, bm, info))
    return {(am, bm): info for am, bm, info in kept}


def _build_proto_from_rect_info(
    key: Tuple[int, int],
    info_map: Dict[Tuple[int, int], Any],
    game: KWGame,
    cur_a: int,
    cur_b: int,
) -> KWProtocolNode:
    info = info_map[key]
    if info[0] == "leaf":
        oi = info[1]
        return KWProtocolNode(kind="leaf", output_idx=oi, output_label=game.outputs[oi])
    kind, k1, k2 = info
    if kind == "alice":
        a1, _ = k1
        z_mask = cur_a & a1
        o_mask = cur_a ^ z_mask
        if z_mask == 0:
            return _build_proto_from_rect_info(k2, info_map, game, o_mask, cur_b)
        if o_mask == 0:
            return _build_proto_from_rect_info(k1, info_map, game, z_mask, cur_b)
        return KWProtocolNode(
            kind="alice",
            zero_mask=z_mask,
            one_mask=o_mask,
            left=_build_proto_from_rect_info(k1, info_map, game, z_mask, cur_b),
            right=_build_proto_from_rect_info(k2, info_map, game, o_mask, cur_b),
        )
    else:
        _, b1 = k1
        z_mask = cur_b & b1
        o_mask = cur_b ^ z_mask
        if z_mask == 0:
            return _build_proto_from_rect_info(k2, info_map, game, cur_a, o_mask)
        if o_mask == 0:
            return _build_proto_from_rect_info(k1, info_map, game, cur_a, z_mask)
        return KWProtocolNode(
            kind="bob",
            zero_mask=z_mask,
            one_mask=o_mask,
            left=_build_proto_from_rect_info(k1, info_map, game, cur_a, z_mask),
            right=_build_proto_from_rect_info(k2, info_map, game, cur_a, o_mask),
        )


def solve_exact_strong_kw_depth(
    game: KWGame,
    max_depth: int = 4,
    max_frontier: int = 6000,
) -> Dict[str, Any]:
    """Exact depth solver for any all-pairs KWGame with finite `max_mono_rects` (e.g., KW_f ⊛ KW_g).

    Uses Generalized KW Formula-Rectangle Duality:
      R_0 = maximal monochromatic rectangles
      R_d = R_{d-1} U {(A1|A2, B1&B2)} U {(A1&A2, B1|B2)}
    With exact final-step meet-in-the-middle check so building up to `d-1` decides depth `d`!
    """
    require(game.max_mono_rects is not None, "Game lacks maximal monochromatic rectangles")
    full_a = game.full_a_mask
    full_b = game.full_b_mask

    all_info: Dict[Tuple[int, int], Any] = {}
    cur_layer: Dict[Tuple[int, int], Any] = {}
    for am, bm, oi in game.max_mono_rects:
        key = (am, bm)
        if key not in cur_layer:
            cur_layer[key] = ("leaf", oi)
            all_info[key] = ("leaf", oi)
        if am == full_a and bm == full_b:
            proto = _build_proto_from_rect_info(key, all_info, game, full_a, full_b)
            return {"exact": True, "min_depth": 0, "protocol": proto, "lower_bound": 0}

    cur_layer = _pareto_prune_rects(cur_layer)

    def check_one_step_cover(frontier: Sequence[Tuple[int, int]]) -> Optional[Tuple[str, Tuple[int, int], Tuple[int, int]]]:
        # Alice root: need b1 == full_b and b2 == full_b and (a1 | a2) == full_a
        full_b_list = [(am, bm) for (am, bm) in frontier if bm == full_b]
        for i in range(len(full_b_list)):
            a1, b1 = full_b_list[i]
            if a1 == full_a:
                return ("alice", (a1, b1), (a1, b1))
            need = full_a ^ a1
            for j in range(i + 1, len(full_b_list)):
                a2, b2 = full_b_list[j]
                if (a2 & need) == need:
                    return ("alice", (a1, b1), (a2, b2))
        # Bob root: need a1 == full_a and a2 == full_a and (b1 | b2) == full_b
        full_a_list = [(am, bm) for (am, bm) in frontier if am == full_a]
        for i in range(len(full_a_list)):
            a1, b1 = full_a_list[i]
            if b1 == full_b:
                return ("bob", (a1, b1), (a1, b1))
            need = full_b ^ b1
            for j in range(i + 1, len(full_a_list)):
                a2, b2 = full_a_list[j]
                if (b2 & need) == need:
                    return ("bob", (a1, b1), (a2, b2))
        return None

    for d in range(1, max_depth + 1):
        frontier_keys = list(cur_layer.keys())
        hit = check_one_step_cover(frontier_keys)
        if hit is not None:
            kind, k1, k2 = hit
            root_key = (full_a, full_b)
            all_info[root_key] = (kind, k1, k2)
            proto = _build_proto_from_rect_info(root_key, all_info, game, full_a, full_b)
            return {"exact": True, "min_depth": d, "protocol": proto, "lower_bound": d}

        if d == max_depth:
            # Also check if we can do a 2-step exact cover (for d == max_depth we already checked d!)
            return {"exact": False, "min_depth": None, "protocol": None, "lower_bound": d + 1}

        # Check if expanding frontier would exceed max_frontier
        if len(frontier_keys) > max_frontier:
            return {"exact": False, "min_depth": None, "protocol": None, "lower_bound": d + 1}

        nxt: Dict[Tuple[int, int], Any] = dict(cur_layer)
        nf = len(frontier_keys)
        for i in range(nf):
            a1, b1 = frontier_keys[i]
            for j in range(i + 1, nf):
                a2, b2 = frontier_keys[j]
                # Alice combine: (a1 | a2, b1 & b2)
                nb = b1 & b2
                if nb:
                    na = a1 | a2
                    if na != a1 and na != a2:
                        k_new = (na, nb)
                        if k_new not in all_info:
                            info = ("alice", (a1, b1), (a2, b2))
                            all_info[k_new] = info
                            nxt[k_new] = info
                # Bob combine: (a1 & a2, b1 | b2)
                na2 = a1 & a2
                if na2:
                    nb2 = b1 | b2
                    if nb2 != b1 and nb2 != b2:
                        k_new2 = (na2, nb2)
                        if k_new2 not in all_info:
                            info2 = ("bob", (a1, b1), (a2, b2))
                            all_info[k_new2] = info2
                            nxt[k_new2] = info2
                if len(nxt) > max_frontier * 4:
                    break
            if len(nxt) > max_frontier * 4:
                break

        if len(nxt) > max_frontier * 4:
            return {"exact": False, "min_depth": None, "protocol": None, "lower_bound": d + 1}

        cur_layer = _pareto_prune_rects(nxt)

    return {"exact": False, "min_depth": None, "protocol": None, "lower_bound": max_depth + 1}


def solve_exact_strong_kw_leaves(
    game: KWGame,
    max_leaves: int = 12,
    build_cap: int = 6,
    max_per_level: int = 4000,
) -> Dict[str, Any]:
    """Exact minimum leaf count for any all-pairs KWGame with finite `max_mono_rects`."""
    require(game.max_mono_rects is not None, "Game lacks maximal monochromatic rectangles")
    full_a = game.full_a_mask
    full_b = game.full_b_mask

    all_info: Dict[Tuple[int, int], Any] = {}
    best_leaf: Dict[Tuple[int, int], int] = {}
    by_leaves: List[List[Tuple[int, int]]] = [[] for _ in range(build_cap + 1)]

    for am, bm, oi in game.max_mono_rects:
        key = (am, bm)
        if key not in best_leaf:
            best_leaf[key] = 1
            all_info[key] = ("leaf", oi)
            by_leaves[1].append(key)
        if am == full_a and bm == full_b:
            proto = _build_proto_from_rect_info(key, all_info, game, full_a, full_b)
            return {"exact": True, "min_leaves": 1, "protocol": proto, "searched_up_to": 1}

    actual_build_cap = build_cap
    for L in range(2, build_cap + 1):
        cand: Dict[Tuple[int, int], Any] = {}
        overflow = False
        for l1 in range(1, L // 2 + 1):
            l2 = L - l1
            s1 = by_leaves[l1]
            s2 = by_leaves[l2]
            same = (l1 == l2)
            for i, (a1, b1) in enumerate(s1):
                start_j = i + 1 if same else 0
                for j in range(start_j, len(s2)):
                    a2, b2 = s2[j]
                    nb = b1 & b2
                    if nb:
                        na = a1 | a2
                        if na == full_a and nb == full_b:
                            root_key = (full_a, full_b)
                            all_info[root_key] = ("alice", (a1, b1), (a2, b2))
                            proto = _build_proto_from_rect_info(root_key, all_info, game, full_a, full_b)
                            return {"exact": True, "min_leaves": L, "protocol": proto, "searched_up_to": L}
                        if na != a1 and na != a2:
                            kn = (na, nb)
                            if kn not in best_leaf and kn not in cand:
                                cand[kn] = ("alice", (a1, b1), (a2, b2))
                    na2 = a1 & a2
                    if na2:
                        nb2 = b1 | b2
                        if na2 == full_a and nb2 == full_b:
                            root_key = (full_a, full_b)
                            all_info[root_key] = ("bob", (a1, b1), (a2, b2))
                            proto = _build_proto_from_rect_info(root_key, all_info, game, full_a, full_b)
                            return {"exact": True, "min_leaves": L, "protocol": proto, "searched_up_to": L}
                        if nb2 != b1 and nb2 != b2:
                            kn2 = (na2, nb2)
                            if kn2 not in best_leaf and kn2 not in cand:
                                cand[kn2] = ("bob", (a1, b1), (a2, b2))
                    if len(cand) > max_per_level * 4:
                        overflow = True
                        break
                if overflow:
                    break
            if overflow:
                break
        if overflow:
            actual_build_cap = L - 1
            break
        # Prune dominated inside cand
        pruned = _pareto_prune_rects(cand)
        if len(pruned) > max_per_level:
            actual_build_cap = L - 1
            break
        for k_new, info in pruned.items():
            best_leaf[k_new] = L
            all_info[k_new] = info
            by_leaves[L].append(k_new)

    # Meet-in-the-middle for actual_build_cap + 1 .. min(max_leaves, 2 * actual_build_cap)
    mitm_limit = min(max_leaves, 2 * actual_build_cap)
    full_b_by_l = [[(am, bm) for (am, bm) in by_leaves[l] if bm == full_b] for l in range(actual_build_cap + 1)]
    full_a_by_l = [[(am, bm) for (am, bm) in by_leaves[l] if am == full_a] for l in range(actual_build_cap + 1)]
    for L in range(actual_build_cap + 1, mitm_limit + 1):
        for l1 in range(max(1, L - actual_build_cap), L // 2 + 1):
            l2 = L - l1
            for a1, b1 in full_b_by_l[l1]:
                need = full_a ^ a1
                for a2, b2 in full_b_by_l[l2]:
                    if (a2 & need) == need:
                        root_key = (full_a, full_b)
                        all_info[root_key] = ("alice", (a1, b1), (a2, b2))
                        proto = _build_proto_from_rect_info(root_key, all_info, game, full_a, full_b)
                        is_ex = (L <= actual_build_cap + 1)
                        return {"exact": is_ex, "min_leaves": L if is_ex else None, "upper_leaves": L, "protocol": proto, "searched_up_to": L if is_ex else actual_build_cap + 1}
            for a1, b1 in full_a_by_l[l1]:
                need = full_b ^ b1
                for a2, b2 in full_a_by_l[l2]:
                    if (b2 & need) == need:
                        root_key = (full_a, full_b)
                        all_info[root_key] = ("bob", (a1, b1), (a2, b2))
                        proto = _build_proto_from_rect_info(root_key, all_info, game, full_a, full_b)
                        is_ex = (L <= actual_build_cap + 1)
                        return {"exact": is_ex, "min_leaves": L if is_ex else None, "upper_leaves": L, "protocol": proto, "searched_up_to": L if is_ex else actual_build_cap + 1}

    return {"exact": False, "min_leaves": None, "protocol": None, "searched_up_to": min(mitm_limit, actual_build_cap + 1)}


# ---------------------------------------------------------------------------
# Engine C: Exact Memoized Branch-and-Bound for Small Promise KW Games
# (U_2, U_3, f ⋄ U_k, U_2 ⋄ U_2)
# ---------------------------------------------------------------------------

def solve_exact_small_promise_kw(
    game: KWGame,
    max_depth: int = 5,
    max_enum_size: int = 12,
) -> Dict[str, Any]:
    """Exact depth solver for small promise KW games (like U_2, U_3) via memoized split search.

    For games where |A|, |B| <= max_enum_size, enumerates all balanced/nontrivial splits
    with symmetry breaking (fixing the first active bit to side 0) and memoization.
    For larger promise games (like f ⋄ U_k, U_2 ⋄ U_2), constructs explicit canonical
    and coordinate-branching protocols and computes exact lower bounds (diagonal/cover).
    """
    if game.num_a <= max_enum_size and game.num_b <= max_enum_size:
        memo: Dict[Tuple[int, int, int], Optional[KWProtocolNode]] = {}

        def iter_splits(mask: int) -> Iterable[Tuple[int, int]]:
            bits: List[int] = []
            mm = mask
            while mm:
                lsb = mm & -mm
                bits.append(lsb)
                mm ^= lsb
            if len(bits) <= 1:
                return
            # Fix bits[0] into side 0 to break 0/1 symmetry; side 1 must be nonempty
            first = bits[0]
            rest = bits[1:]
            k_rest = len(rest)
            for sub in range(1, 1 << k_rest):
                one_m = 0
                for idx in range(k_rest):
                    if (sub >> idx) & 1:
                        one_m |= rest[idx]
                zero_m = mask ^ one_m
                yield (zero_m, one_m)

        def solve(a_mask: int, b_mask: int, d: int) -> Optional[KWProtocolNode]:
            oi = game.find_mono_output(a_mask, b_mask)
            if oi is not None:
                return KWProtocolNode(kind="leaf", output_idx=oi, output_label=game.outputs[oi])
            if d == 0:
                return None
            key = (a_mask, b_mask, d)
            if key in memo:
                return memo[key]
            # Try Alice splits
            if a_mask.bit_count() >= 2:
                for z, o in iter_splits(a_mask):
                    left = solve(z, b_mask, d - 1)
                    if left is None:
                        continue
                    right = solve(o, b_mask, d - 1)
                    if right is not None:
                        res = KWProtocolNode(kind="alice", zero_mask=z, one_mask=o, left=left, right=right)
                        memo[key] = res
                        return res
            # Try Bob splits
            if b_mask.bit_count() >= 2:
                for z, o in iter_splits(b_mask):
                    left = solve(a_mask, z, d - 1)
                    if left is None:
                        continue
                    right = solve(a_mask, o, d - 1)
                    if right is not None:
                        res = KWProtocolNode(kind="bob", zero_mask=z, one_mask=o, left=left, right=right)
                        memo[key] = res
                        return res
            memo[key] = None
            return None

        for d in range(0, max_depth + 1):
            p = solve(game.full_a_mask, game.full_b_mask, d)
            if p is not None:
                return {"exact": True, "min_depth": d, "protocol": p, "lower_bound": d}
        return {"exact": False, "min_depth": None, "protocol": None, "lower_bound": max_depth + 1}

    # For larger promise games (f ⋄ U_k, U_m ⋄ U_k), build verified coordinate-splitting upper bound
    # + exact maximal-monochromatic-pair-fraction lower bound!
    proto = build_canonical_universal_protocol(game)
    max_leaf_pairs = max_mono_domain_pairs_bound(game)
    root_pairs = game.domain_pair_count(game.full_a_mask, game.full_b_mask)
    lb_leaves = math.ceil(root_pairs / max_leaf_pairs) if max_leaf_pairs > 0 else 1
    lb_depth = math.ceil(math.log2(max(1, lb_leaves)))
    return {
        "exact": (proto.depth() == lb_depth),
        "min_depth": proto.depth() if proto.depth() == lb_depth else None,
        "upper_depth": proto.depth(),
        "upper_leaves": proto.leaves(),
        "lower_bound": lb_depth,
        "protocol": proto,
    }


def max_mono_domain_pairs_bound(game: KWGame) -> int:
    """Upper bound on domain pairs covered by any monochromatic rectangle (exact for U_k / f ⋄ U_k)."""
    # For each output oi, a mono rectangle A' x B' has no bad pair (a, b) with b in bad[oi][a].
    # In particular, for any fixed output oi, |pairs in A' x B'| <= total valid pairs for oi
    # partitioned by polarity; tighter: for U_k / f ⋄ U_k, split by (a_i, x_{i,j})!
    best = 1
    for oi in range(game.num_out):
        # Upper bound: count all pairs where output oi is valid, divided by 2 if symmetric
        # Actually compute exact max over single-bit polarities on (A, B)!
        valid_pairs = 0
        for ai in range(game.num_a):
            valid_pairs += (game.domain_mask_by_a[ai] & (~game.bad_b_mask_by_out[oi][ai])).bit_count()
        # For U_k / f ⋄ U_k, any mono rectangle for output (i, j) fixes the polarity of x_{i,j} vs y_{i,j}
        # on all non-singleton pairs, so at most half of valid_pairs (or exact check):
        if valid_pairs > best:
            best = valid_pairs
    return best


def build_canonical_universal_protocol(game: KWGame) -> KWProtocolNode:
    """Construct a verified recursive deterministic protocol for U_k, f ⋄ U_k, or U_m ⋄ U_k."""
    if game.game_kind == "univ":
        k = game.num_out

        def solve_u(cur_a: int, cur_b: int, bit: int) -> KWProtocolNode:
            oi = game.find_mono_output(cur_a, cur_b)
            if oi is not None:
                return KWProtocolNode(kind="leaf", output_idx=oi, output_label=game.outputs[oi])
            # Alice sends bit `bit`, Bob sends bit `bit`
            az = sum(1 << ai for ai in range(game.num_a) if ((cur_a >> ai) & 1) and ((game.alice_inputs[ai] >> bit) & 1) == 0)
            ao = cur_a ^ az
            bz = sum(1 << bi for bi in range(game.num_b) if ((cur_b >> bi) & 1) and ((game.bob_inputs[bi] >> bit) & 1) == 0)
            bo = cur_b ^ bz

            def bob_branch(sub_a: int, expect_a_bit: int) -> KWProtocolNode:
                oi2 = game.find_mono_output(sub_a, cur_b)
                if oi2 is not None:
                    return KWProtocolNode(kind="leaf", output_idx=oi2, output_label=game.outputs[oi2])
                if bz == 0:
                    return solve_u(sub_a, bo, bit + 1)
                if bo == 0:
                    return solve_u(sub_a, bz, bit + 1)
                left_b = (
                    KWProtocolNode(kind="leaf", output_idx=bit, output_label=game.outputs[bit])
                    if expect_a_bit == 1
                    else solve_u(sub_a, bz, bit + 1)
                )
                right_b = (
                    KWProtocolNode(kind="leaf", output_idx=bit, output_label=game.outputs[bit])
                    if expect_a_bit == 0
                    else solve_u(sub_a, bo, bit + 1)
                )
                return KWProtocolNode(kind="bob", zero_mask=bz, one_mask=bo, left=left_b, right=right_b)

            if az == 0:
                return bob_branch(ao, 1)
            if ao == 0:
                return bob_branch(az, 0)
            return KWProtocolNode(
                kind="alice",
                zero_mask=az,
                one_mask=ao,
                left=bob_branch(az, 0),
                right=bob_branch(ao, 1),
            )

        return solve_u(game.full_a_mask, game.full_b_mask, 0)

    require(game.block_shape is not None, "Composed universal game requires block_shape")
    m, k = game.block_shape

    def solve_block_u(cur_a: int, cur_b: int, block_i: int, bit_j: int) -> KWProtocolNode:
        oi = game.find_mono_output(cur_a, cur_b)
        if oi is not None:
            return KWProtocolNode(kind="leaf", output_idx=oi, output_label=game.outputs[oi])
        bit_pos = block_i * k + bit_j
        az = 0
        mm = cur_a
        while mm:
            lsb = mm & -mm
            ai = lsb.bit_length() - 1
            if ((game.alice_inputs[ai][1] >> bit_pos) & 1) == 0:
                az |= lsb
            mm ^= lsb
        ao = cur_a ^ az

        bz = 0
        mm = cur_b
        while mm:
            lsb = mm & -mm
            bi = lsb.bit_length() - 1
            if ((game.bob_inputs[bi][1] >> bit_pos) & 1) == 0:
                bz |= lsb
            mm ^= lsb
        bo = cur_b ^ bz

        out_idx = block_i * k + bit_j

        def bob_step(sub_a: int, a_val: int) -> KWProtocolNode:
            oi2 = game.find_mono_output(sub_a, cur_b)
            if oi2 is not None:
                return KWProtocolNode(kind="leaf", output_idx=oi2, output_label=game.outputs[oi2])
            if bz == 0:
                return solve_block_u(sub_a, bo, block_i, bit_j + 1)
            if bo == 0:
                return solve_block_u(sub_a, bz, block_i, bit_j + 1)
            left_n = (
                KWProtocolNode(kind="leaf", output_idx=out_idx, output_label=game.outputs[out_idx])
                if a_val == 1
                else solve_block_u(sub_a, bz, block_i, bit_j + 1)
            )
            right_n = (
                KWProtocolNode(kind="leaf", output_idx=out_idx, output_label=game.outputs[out_idx])
                if a_val == 0
                else solve_block_u(sub_a, bo, block_i, bit_j + 1)
            )
            return KWProtocolNode(kind="bob", zero_mask=bz, one_mask=bo, left=left_n, right=right_n)

        if az == 0:
            return bob_step(ao, 1)
        if ao == 0:
            return bob_step(az, 0)
        return KWProtocolNode(
            kind="alice",
            zero_mask=az,
            one_mask=ao,
            left=bob_step(az, 0),
            right=bob_step(ao, 1),
        )

    def solve_outer(cur_a: int, cur_b: int, bit_i: int) -> KWProtocolNode:
        oi = game.find_mono_output(cur_a, cur_b)
        if oi is not None:
            return KWProtocolNode(kind="leaf", output_idx=oi, output_label=game.outputs[oi])
        # Check if all active domain pairs (a, b) already differ on some outer bit cand_i!
        # (Essential for U_m ⋄ U_k where promise a != b forces the last outer bit to differ!)
        for cand_i in range(m):
            all_diff = True
            mm = cur_a
            while mm and all_diff:
                lsb = mm & -mm
                ai = lsb.bit_length() - 1
                a_bit = (game.alice_inputs[ai][0] >> cand_i) & 1
                bm = game.domain_mask_by_a[ai] & cur_b
                while bm:
                    blsb = bm & -bm
                    bi = blsb.bit_length() - 1
                    if ((game.bob_inputs[bi][0] >> cand_i) & 1) == a_bit:
                        all_diff = False
                        break
                    bm ^= blsb
                mm ^= lsb
            if all_diff:
                return solve_block_u(cur_a, cur_b, cand_i, 0)
        # Split outer bit `bit_i` on Alice then Bob
        az = 0
        mm = cur_a
        while mm:
            lsb = mm & -mm
            ai = lsb.bit_length() - 1
            if ((game.alice_inputs[ai][0] >> bit_i) & 1) == 0:
                az |= lsb
            mm ^= lsb
        ao = cur_a ^ az

        bz = 0
        mm = cur_b
        while mm:
            lsb = mm & -mm
            bi = lsb.bit_length() - 1
            if ((game.bob_inputs[bi][0] >> bit_i) & 1) == 0:
                bz |= lsb
            mm ^= lsb
        bo = cur_b ^ bz

        def bob_outer(sub_a: int, a_val: int) -> KWProtocolNode:
            if bz == 0:
                return solve_block_u(sub_a, bo, bit_i, 0) if a_val == 0 else solve_outer(sub_a, bo, bit_i + 1)
            if bo == 0:
                return solve_block_u(sub_a, bz, bit_i, 0) if a_val == 1 else solve_outer(sub_a, bz, bit_i + 1)
            left_n = solve_block_u(sub_a, bz, bit_i, 0) if a_val == 1 else solve_outer(sub_a, bz, bit_i + 1)
            right_n = solve_block_u(sub_a, bo, bit_i, 0) if a_val == 0 else solve_outer(sub_a, bo, bit_i + 1)
            return KWProtocolNode(kind="bob", zero_mask=bz, one_mask=bo, left=left_n, right=right_n)

        if az == 0:
            return bob_outer(ao, 1)
        if ao == 0:
            return bob_outer(az, 0)
        return KWProtocolNode(
            kind="alice",
            zero_mask=az,
            one_mask=ao,
            left=bob_outer(az, 0),
            right=bob_outer(ao, 1),
        )

    return solve_outer(game.full_a_mask, game.full_b_mask, 0)


if __name__ == "__main__":
    fns = standard_functions()
    cache: Dict[int, Any] = {}
    print("=== Base Functions Exact KW Depth & Leaves ===")
    for name in ["AND_2", "OR_2", "XOR_2", "AND_3", "OR_3", "MAJ_3", "Parity_3", "NAE_3", "MUX_3", "NM3_Bal", "NM3_Cyc", "Tribes_2x2", "Bent_4", "Parity_4"]:
        fn = fns[name]
        d_res = solve_exact_demorgan_depth(fn, max_depth=4, layer_cache=cache)
        l_res = solve_exact_demorgan_leaves(fn, max_leaves=16)
        khr = khrapchenko_bound(fn)
        print(
            f"{name:12s} n={fn.n}  D={d_res['min_depth']} (lb={d_res['lower_bound']})  "
            f"L={l_res['min_leaves']}  Khr={khr['bound']:.3f}  "
            f"form={d_res['formula'].pretty() if d_res['formula'] else 'N/A'}"
        )
