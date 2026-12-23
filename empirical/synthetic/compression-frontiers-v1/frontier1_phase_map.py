#!/usr/bin/env python3
"""Frontier 1: Unified Total-Cost Phase Map (author-built-synthetic).

Pure Python 3 stdlib only (`fractions.Fraction`, `int`, `heapq`, `math`, `random`).
Zero bare `assert` statements (safe under `python3 -B -O`).

Compares four actual lossless encoders/decoders over compositional and non-compositional
(scrambled null-control) worlds, measuring all five lifecycle cost components matching
`Dao.Core.Communication.TotalCostPhaseMap` and
`Dao.Analysis.Decision.UnifiedCommunicationCost`:

  1. `opaque_niche`       : Huffman variable-length prefix code over full composite messages.
  2. `flat_quotient`      : Fixed-width code over causal equivalence classes (no factorization).
  3. `pure_compositional` : Self-delimiting rooted grammar DAG spelling each query over `m` roots.
  4. `two_speed_hybrid`   : Cached hot core (short prefix codes) + compositional DAG tail fallback.

Regimes exported for deterministic evaluation (no RESULTS.md written here):
  - Regime A : Stationary single-niche stream (opaque niche wins).
  - Regime B : High drift/shift + combinatorial novel tail (compositional beats opaque & flat).
  - Regime C : Mixed stationary core + drifting novel tail (two-speed beats both).
  - Regime D : Strategic conflict sweep across Crawford-Sobel cap `g/d` with/without probe.
  - Regime E : Null control — scrambled bijection world (compositional loses to opaque/flat).
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import heapq
import math
import random
from typing import Dict, List, Mapping, Sequence, Tuple

Query = Tuple[int, ...]
MessageTable = Mapping[Query, int]


# ---------------------------------------------------------------------------
# Exact cost accounting matching TotalCostPhaseMap.LifecycleCost
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class LifecycleCost:
    wire_cost: int
    learn_cost: int
    ground_cost: int
    repair_cost: int
    distortion_cost: Fraction
    roundtrip_ok: bool

    @property
    def total(self) -> Fraction:
        return (
            Fraction(self.wire_cost + self.learn_cost + self.ground_cost + self.repair_cost)
            + self.distortion_cost
        )

    def as_dict(self) -> Dict[str, object]:
        return {
            "wire_cost": self.wire_cost,
            "learn_cost": self.learn_cost,
            "ground_cost": self.ground_cost,
            "repair_cost": self.repair_cost,
            "distortion_cost": str(self.distortion_cost),
            "total": str(self.total),
            "total_float": float(self.total),
            "roundtrip_ok": self.roundtrip_ok,
        }


def bit_width(n: int) -> int:
    """Minimum fixed bit width required to index `n` distinct symbols (at least 1)."""
    if n <= 1:
        return 1
    return (n - 1).bit_length()


class _HuffNode:
    __slots__ = ("left", "right")

    def __init__(self, left: object, right: object) -> None:
        self.left = left
        self.right = right


def build_huffman_codes(freqs: Mapping[object, int]) -> Tuple[Dict[object, str], Dict[str, object]]:
    """Build deterministic binary Huffman prefix code tables from positive symbol counts."""
    items = sorted(((count, idx, sym) for idx, (sym, count) in enumerate(freqs.items()) if count > 0),
                   key=lambda t: (t[0], t[1]))
    if not items:
        return {}, {}
    if len(items) == 1:
        sym = items[0][2]
        return {sym: "0"}, {"0": sym}

    heap: List[Tuple[int, int, object]] = []
    next_id = len(items)
    for count, idx, sym in items:
        heapq.heappush(heap, (count, idx, sym))

    while len(heap) > 1:
        c1, id1, n1 = heapq.heappop(heap)
        c2, id2, n2 = heapq.heappop(heap)
        heapq.heappush(heap, (c1 + c2, next_id, _HuffNode(n1, n2)))
        next_id += 1

    enc: Dict[object, str] = {}

    def walk(node: object, prefix: str) -> None:
        if isinstance(node, _HuffNode):
            walk(node.left, prefix + "0")
            walk(node.right, prefix + "1")
        else:
            enc[node] = prefix

    walk(heap[0][2], "")
    dec = {bits: sym for sym, bits in enc.items()}
    return enc, dec


def decode_prefix_stream(bits: str, dec: Mapping[str, object]) -> List[object]:
    """Decode a concatenated prefix-free bitstring using `dec`."""
    out: List[object] = []
    buf = ""
    for ch in bits:
        buf += ch
        if buf in dec:
            out.append(dec[buf])
            buf = ""
    if buf:
        raise ValueError(f"trailing undecoded bits: {buf!r}")
    return out


# ---------------------------------------------------------------------------
# World generators: compositional vs scrambled non-compositional bijection
# ---------------------------------------------------------------------------

def compositional_outcome(q: Query, root_weights: Sequence[int], mod_base: int) -> int:
    """Deterministic compositional rule: weighted positional sum modulo `mod_base`."""
    total = 0
    for pos, r in enumerate(q):
        total += (pos + 1) * root_weights[r]
    return total % mod_base


def all_queries(roots: int, depth: int) -> List[Query]:
    """Enumerate all `roots^depth` root tuples in deterministic lexicographic order."""
    if depth == 0:
        return [()]
    prev = all_queries(roots, depth - 1)
    return [p + (r,) for p in prev for r in range(roots)]


def build_compositional_world(
    roots: int, depth: int, mod_base: int, seed: int
) -> Tuple[Dict[Query, int], List[int]]:
    rng = random.Random(seed)
    weights = [rng.randrange(1, max(2, mod_base)) for _ in range(roots)]
    table = {q: compositional_outcome(q, weights, mod_base) for q in all_queries(roots, depth)}
    return table, weights


def build_scrambled_world(
    roots: int, depth: int, mod_base: int, seed: int
) -> Dict[Query, int]:
    """Null-control world: randomly permutes outcomes across queries, destroying compositionality."""
    queries = all_queries(roots, depth)
    base_table, _ = build_compositional_world(roots, depth, mod_base, seed)
    rng = random.Random(seed + 10007)
    values = [base_table[q] for q in queries]
    rng.shuffle(values)
    return dict(zip(queries, values))


def drift_world_weights(
    weights: Sequence[int], mod_base: int, rng: random.Random
) -> List[int]:
    """Mutate one root weight (local root-level drift)."""
    new_w = list(weights)
    idx = rng.randrange(len(new_w))
    delta = rng.randrange(1, max(2, mod_base))
    new_w[idx] = (new_w[idx] + delta) % mod_base
    if new_w[idx] == 0:
        new_w[idx] = 1
    return new_w


# ---------------------------------------------------------------------------
# Four actual encoders/decoders
# ---------------------------------------------------------------------------

class OpaqueNicheCodec:
    """Frequency-optimal Huffman prefix code over full composite queries."""

    def __init__(self, train_stream: Sequence[Query], table: MessageTable) -> None:
        self.table = dict(table)
        freqs: Dict[Query, int] = {}
        for q in train_stream:
            freqs[q] = freqs.get(q, 0) + 1
        # Ensure every known query in the table has a code entry (count 1 fallback).
        for q in table:
            freqs.setdefault(q, 1)
        self.enc, self.dec = build_huffman_codes(freqs)
        self.fallback_bits = bit_width(len(self.table))

    def encode_stream(self, stream: Sequence[Query]) -> str:
        parts: List[str] = []
        for q in stream:
            if q in self.enc:
                parts.append(self.enc[q])
            else:
                raise KeyError(f"opaque codec missing unseen query {q}")
        return "".join(parts)

    def encode_query_with_fallback(self, q: Query) -> Tuple[str, bool]:
        if q in self.enc:
            return self.enc[q], True
        return "", False

    def decode_stream(self, bits: str) -> List[Query]:
        return [item for item in decode_prefix_stream(bits, self.dec)]  # type: ignore[misc]

    def table_description_bits(self) -> int:
        # One entry per composite query: key bits + outcome/code length overhead.
        total_code_len = sum(len(code) for code in self.enc.values())
        return len(self.enc) * 4 + total_code_len


class FlatQuotientCodec:
    """Fixed-width prefix code over causal equivalence classes (no compositional factorization)."""

    def __init__(self, table: MessageTable) -> None:
        self.table = dict(table)
        self.classes: Dict[int, List[Query]] = {}
        for q, out in sorted(table.items()):
            self.classes.setdefault(out, []).append(q)
        self.class_ids = sorted(self.classes.keys())
        self.width = bit_width(len(self.class_ids))
        self.enc_class = {
            cid: format(i, f"0{self.width}b") for i, cid in enumerate(self.class_ids)
        }
        self.dec_class = {bits: cid for cid, bits in self.enc_class.items()}

    def encode_outcomes(self, stream: Sequence[Query], table: MessageTable) -> str:
        return "".join(self.enc_class[table[q]] for q in stream)

    def decode_outcomes(self, bits: str) -> List[int]:
        out: List[int] = []
        for i in range(0, len(bits), self.width):
            chunk = bits[i : i + self.width]
            out.append(self.dec_class[chunk])
        return out

    def table_description_bits(self) -> int:
        # Must store full mapping from every query to its equivalence class ID.
        return len(self.table) * (self.width + 2)


class PureCompositionalCodec:
    """Rooted DAG grammar spelling every query as length-prefixed root tokens.

    Self-delimiting wire format: for each token, emit `1` + `root_width`-bit root index;
    end each query spelling with `0` (exact analog of `2 * R` in `shortRulesCostLittle`).
    """

    def __init__(
        self,
        roots: int,
        depth: int,
        root_weights: Sequence[int],
        mod_base: int,
        *,
        is_compositional: bool = True,
        fallback_table: MessageTable | None = None,
    ) -> None:
        self.roots = roots
        self.depth = depth
        self.root_weights = list(root_weights)
        self.mod_base = mod_base
        self.root_width = bit_width(roots)
        self.is_compositional = is_compositional
        # When forced to describe a scrambled (non-compositional) world, a compositional
        # codec loses factorization and must attach a full exception table.
        self.exception_table: Dict[Query, int] = {}
        if not is_compositional and fallback_table is not None:
            for q, out in fallback_table.items():
                if compositional_outcome(q, self.root_weights, self.mod_base) != out:
                    self.exception_table[q] = out

    def encode_query(self, q: Query) -> str:
        parts: List[str] = []
        for r in q:
            parts.append("1" + format(r, f"0{self.root_width}b"))
        parts.append("0")
        return "".join(parts)

    def encode_stream(self, stream: Sequence[Query]) -> str:
        return "".join(self.encode_query(q) for q in stream)

    def decode_stream(self, bits: str) -> List[Query]:
        queries: List[Query] = []
        cur: List[int] = []
        i = 0
        n = len(bits)
        while i < n:
            tag = bits[i]
            i += 1
            if tag == "0":
                queries.append(tuple(cur))
                cur = []
            elif tag == "1":
                tok = bits[i : i + self.root_width]
                i += self.root_width
                cur.append(int(tok, 2))
            else:
                raise ValueError(f"invalid tag bit {tag!r}")
        if cur:
            raise ValueError("unterminated compositional spelling")
        return queries

    def predict_outcome(self, q: Query) -> int:
        if q in self.exception_table:
            return self.exception_table[q]
        return compositional_outcome(q, self.root_weights, self.mod_base)

    def rule_description_bits(self) -> int:
        # m roots (each root weight + id) + combination rule + any non-compositional exceptions.
        exc_bits = len(self.exception_table) * (self.root_width * self.depth + bit_width(self.mod_base) + 4)
        return self.roots * (self.root_width + bit_width(self.mod_base)) + 6 + exc_bits


class TwoSpeedHybridCodec:
    """Cached hot core (short prefix code) + PureCompositionalCodec DAG fallback.

    Wire format:
      - `0` + core Huffman code for hot cached queries.
      - `1` + self-delimiting compositional spelling for rare/novel tail queries.
    """

    def __init__(
        self,
        core_freqs: Mapping[Query, int],
        comp: PureCompositionalCodec,
        cache_size: int,
    ) -> None:
        ranked = sorted(core_freqs.items(), key=lambda kv: (-kv[1], kv[0]))
        hot = dict(ranked[:cache_size])
        self.core_enc, self.core_dec = build_huffman_codes(hot)
        self.comp = comp

    def encode_stream(self, stream: Sequence[Query]) -> str:
        parts: List[str] = []
        for q in stream:
            if q in self.core_enc:
                parts.append("0" + self.core_enc[q])
            else:
                parts.append("1" + self.comp.encode_query(q))
        return "".join(parts)

    def decode_stream(self, bits: str) -> List[Query]:
        queries: List[Query] = []
        i = 0
        n = len(bits)
        while i < n:
            mode = bits[i]
            i += 1
            if mode == "0":
                buf = ""
                while buf not in self.core_dec:
                    if i >= n:
                        raise ValueError("truncated core code in two-speed stream")
                    buf += bits[i]
                    i += 1
                queries.append(self.core_dec[buf])  # type: ignore[arg-type]
            elif mode == "1":
                cur: List[int] = []
                while True:
                    if i >= n:
                        raise ValueError("truncated compositional code in two-speed stream")
                    tag = bits[i]
                    i += 1
                    if tag == "0":
                        queries.append(tuple(cur))
                        break
                    tok = bits[i : i + self.comp.root_width]
                    i += self.comp.root_width
                    cur.append(int(tok, 2))
            else:
                raise ValueError(f"invalid two-speed mode bit {mode!r}")
        return queries

    def cache_description_bits(self) -> int:
        return len(self.core_enc) * 3 + sum(len(c) for c in self.core_enc.values())


# ---------------------------------------------------------------------------
# Strategic conflict (Crawford-Sobel exact Fraction math)
# ---------------------------------------------------------------------------

def crawford_sobel_max_words(g_over_d: Fraction) -> int:
    """Exact max believable partition size N* where g/d * N*(N*-1) < 1."""
    if g_over_d < 0:
        raise ValueError("g_over_d must be non-negative")
    if g_over_d == 0:
        # Unbounded; caller specifies finite cap separately.
        return -1
    n = 1
    while g_over_d * ((n + 1) * n) < 1:
        n += 1
    return n


def crawford_sobel_mse(g_over_d: Fraction, n_words: int) -> Fraction:
    """Exact mean squared miss: 1 / (12 N^2) + (g/d)^2 (N^2 - 1) / 12."""
    n2 = Fraction(n_words * n_words)
    return Fraction(1, 12) / n2 + (g_over_d * g_over_d) * (n2 - 1) / 12


def crawford_sobel_partition(g_over_d: Fraction, n_words: int) -> Tuple[List[Fraction], List[Fraction]]:
    """Exact cut points x[0..N] and midpoint answers a[0..N-1] on [0, 1]."""
    if n_words < 1:
        raise ValueError("n_words must be >= 1")
    if g_over_d * (n_words * (n_words - 1)) >= 1:
        raise ValueError(f"N={n_words} is not believable at g/d={g_over_d}")
    w1 = (1 - g_over_d * (n_words * (n_words - 1))) / n_words
    cuts = [Fraction(i) * w1 + g_over_d * (i * (i - 1)) for i in range(n_words + 1)]
    answers = [(cuts[i] + cuts[i + 1]) / 2 for i in range(n_words)]
    return cuts, answers


def strategic_distortion_penalty(bias: Fraction | int, probe: Fraction | int) -> Fraction:
    """Exact analog of `TotalCostPhaseMap.strategicDistortion bias probe = max(0, 2*bias - probe)`."""
    diff = 2 * Fraction(bias) - Fraction(probe)
    return diff if diff > 0 else Fraction(0)


# ---------------------------------------------------------------------------
# Generic regime evaluator using actual codec encode/decode roundtrips
# ---------------------------------------------------------------------------

def evaluate_architectures(
    *,
    roots: int,
    depth: int,
    mod_base: int,
    core_stream: Sequence[Query],
    novel_stream: Sequence[Query],
    table: MessageTable,
    root_weights: Sequence[int],
    drift_steps: int,
    shift_steps: int,
    bias: int,
    probe: int,
    cache_size: int = 2,
    is_compositional: bool = True,
    opaque_repair_unit: int = 0,
    flat_repair_unit: int = 0,
    comp_repair_unit: int = 0,
    cache_maint_unit: int = 0,
    ground_unit: int = 1,
    include_flat_wire_as_outcome: bool = False,
) -> Dict[str, LifecycleCost]:
    """Run all 4 codecs on the stream, verify lossless roundtrips, and return exact costs."""
    full_stream = list(core_stream) + list(novel_stream)
    churn = drift_steps + shift_steps
    dist = strategic_distortion_penalty(bias, probe)

    # 1. Opaque Niche Codec (Huffman over full composite messages)
    opaque = OpaqueNicheCodec(core_stream if core_stream else full_stream, table)
    op_bits = opaque.encode_stream(full_stream)
    op_decoded = opaque.decode_stream(op_bits)
    op_ok = op_decoded == full_stream
    # Unseen novel queries force ad-hoc table expansion/grounding for opaque code.
    core_set = set(core_stream)
    novel_types = len({q for q in novel_stream if q not in core_set})
    op_rep = opaque_repair_unit if opaque_repair_unit > 0 else len(table) * 2
    op_cost = LifecycleCost(
        wire_cost=len(op_bits),
        learn_cost=opaque.table_description_bits(),
        ground_cost=len(table) * ground_unit + novel_types * 2,
        repair_cost=churn * op_rep,
        distortion_cost=dist,
        roundtrip_ok=op_ok,
    )

    # 2. Flat Quotient Codec (fixed-width code over causal classes).
    # For outcome-only transmission (`include_flat_wire_as_outcome=True`), charge `len(flat_bits)`.
    # For exact query-level recovery matching the other 3 codecs, charge fixed index width
    # `bit_width(len(table))` per query (class ID alone cannot invert a many-to-one quotient).
    flat = FlatQuotientCodec(table)
    flat_bits = flat.encode_outcomes(full_stream, table)
    flat_decoded = flat.decode_outcomes(flat_bits)
    expected_outcomes = [table[q] for q in full_stream]
    flat_ok = flat_decoded == expected_outcomes
    flat_rep = flat_repair_unit if flat_repair_unit > 0 else len(table) * 2
    flat_wire = len(flat_bits) if include_flat_wire_as_outcome else len(full_stream) * bit_width(len(table))
    flat_cost = LifecycleCost(
        wire_cost=flat_wire,
        learn_cost=flat.table_description_bits(),
        ground_cost=len(table) * ground_unit,
        repair_cost=churn * flat_rep,
        distortion_cost=dist,
        roundtrip_ok=flat_ok,
    )

    # 3. Pure Compositional Codec (rooted DAG grammar)
    comp = PureCompositionalCodec(
        roots, depth, root_weights, mod_base,
        is_compositional=is_compositional,
        fallback_table=None if is_compositional else table,
    )
    comp_bits = comp.encode_stream(full_stream)
    comp_decoded = comp.decode_stream(comp_bits)
    comp_pred_ok = all(comp.predict_outcome(q) == table[q] for q in full_stream)
    comp_ok = (comp_decoded == full_stream) and comp_pred_ok
    comp_rep = comp_repair_unit if comp_repair_unit > 0 else (roots + 2 if is_compositional else len(table) * 2)
    comp_ground = (depth + roots) * ground_unit if is_compositional else len(table) * ground_unit
    comp_cost = LifecycleCost(
        wire_cost=len(comp_bits),
        learn_cost=comp.rule_description_bits(),
        ground_cost=comp_ground,
        repair_cost=churn * comp_rep,
        distortion_cost=dist,
        roundtrip_ok=comp_ok,
    )

    # 4. Two-Speed Hybrid Codec (cached hot core + compositional tail)
    core_freqs: Dict[Query, int] = {}
    for q in core_stream:
        core_freqs[q] = core_freqs.get(q, 0) + 1
    ts = TwoSpeedHybridCodec(core_freqs, comp, cache_size=cache_size)
    ts_bits = ts.encode_stream(full_stream)
    ts_decoded = ts.decode_stream(ts_bits)
    ts_ok = (ts_decoded == full_stream) and comp_pred_ok
    c_maint = cache_maint_unit if cache_maint_unit > 0 else max(1, cache_size // 2)
    ts_cost = LifecycleCost(
        wire_cost=len(ts_bits),
        learn_cost=comp.rule_description_bits() + ts.cache_description_bits(),
        ground_cost=comp_ground,
        repair_cost=churn * (comp_rep + c_maint),
        distortion_cost=dist,
        roundtrip_ok=ts_ok,
    )

    return {
        "opaque_niche": op_cost,
        "flat_quotient": flat_cost,
        "pure_compositional": comp_cost,
        "two_speed_hybrid": ts_cost,
    }


def winner_of(costs: Mapping[str, LifecycleCost]) -> str:
    """Return the lowest-total-cost architecture (deterministic tie-break by name)."""
    return min(sorted(costs.keys()), key=lambda k: costs[k].total)


# ---------------------------------------------------------------------------
# Five benchmark regimes
# ---------------------------------------------------------------------------

def score_regime_a(seed: int = 101) -> Dict[str, object]:
    """Regime A: Stationary single-niche stream (opaque niche wins)."""
    roots, depth, mod_base = 3, 2, 5
    table, weights = build_compositional_world(roots, depth, mod_base, seed)
    queries = all_queries(roots, depth)
    # Heavily skewed stationary core repeated many times; zero drift/shift/novel.
    hot_a, hot_b = queries[0], queries[1]
    core_stream = [hot_a] * 360 + [hot_b] * 120 + queries[2:] * 4
    costs = evaluate_architectures(
        roots=roots, depth=depth, mod_base=mod_base,
        core_stream=core_stream, novel_stream=[],
        table=table, root_weights=weights,
        drift_steps=0, shift_steps=0, bias=0, probe=0,
        cache_size=2,
    )
    return {
        "regime": "A_stationary_niche",
        "winner": winner_of(costs),
        "costs": {k: v.as_dict() for k, v in costs.items()},
    }


# Shared cache maintenance unit across Regimes B and C for an apples-to-apples comparison.
DEFAULT_CACHE_MAINT_UNIT = 4


def fit_best_root_weights(
    table: MessageTable, roots: int, mod_base: int
) -> List[int]:
    """Deterministic coordinate-ascent fit of nominal root weights maximizing matches on `table`."""
    weights = [1 for _ in range(roots)]
    queries = sorted(table.keys())
    best_hits = sum(1 for q in queries if compositional_outcome(q, weights, mod_base) == table[q])
    for _ in range(2):
        improved = False
        for i in range(roots):
            cur_val = weights[i]
            for cand in range(1, mod_base):
                weights[i] = cand
                hits = sum(
                    1 for q in queries if compositional_outcome(q, weights, mod_base) == table[q]
                )
                if hits > best_hits:
                    best_hits = hits
                    cur_val = cand
                    improved = True
            weights[i] = cur_val
        if not improved:
            break
    return weights


def score_regime_b(seed: int = 202) -> Dict[str, object]:
    """Regime B: High cross-tribe drift + combinatorial novel queries (compositional wins)."""
    roots, depth, mod_base = 4, 3, 7
    table, weights = build_compositional_world(roots, depth, mod_base, seed)
    rng = random.Random(seed)
    queries = all_queries(roots, depth)
    # Small core + many novel combinations + high drift/shift churn.
    novel_stream = [rng.choice(queries) for _ in range(120)]
    core_stream = queries[:4] * 3
    costs = evaluate_architectures(
        roots=roots, depth=depth, mod_base=mod_base,
        core_stream=core_stream, novel_stream=novel_stream,
        table=table, root_weights=weights,
        drift_steps=12, shift_steps=10, bias=0, probe=0,
        cache_size=2,
        cache_maint_unit=DEFAULT_CACHE_MAINT_UNIT,
    )
    return {
        "regime": "B_drift_and_novelty",
        "winner": winner_of(costs),
        "cache_maint_unit": DEFAULT_CACHE_MAINT_UNIT,
        "costs": {k: v.as_dict() for k, v in costs.items()},
    }


def score_regime_c(seed: int = 303) -> Dict[str, object]:
    """Regime C: Mixed stationary hot core + drifting novel tail (two-speed hybrid wins)."""
    roots, depth, mod_base = 4, 3, 7
    table, weights = build_compositional_world(roots, depth, mod_base, seed)
    rng = random.Random(seed)
    queries = all_queries(roots, depth)
    hot_a, hot_b = queries[0], queries[1]
    core_stream = [hot_a] * 320 + [hot_b] * 120
    novel_stream = [rng.choice(queries[2:]) for _ in range(100)]
    costs = evaluate_architectures(
        roots=roots, depth=depth, mod_base=mod_base,
        core_stream=core_stream, novel_stream=novel_stream,
        table=table, root_weights=weights,
        drift_steps=8, shift_steps=6, bias=0, probe=0,
        cache_size=2,
        cache_maint_unit=DEFAULT_CACHE_MAINT_UNIT,
    )
    return {
        "regime": "C_mixed_core_and_tail",
        "winner": winner_of(costs),
        "cache_maint_unit": DEFAULT_CACHE_MAINT_UNIT,
        "costs": {k: v.as_dict() for k, v in costs.items()},
    }


def score_regime_d(seed: int = 404) -> Dict[str, object]:
    """Regime D: Strategic conflict sweep across Crawford-Sobel cap g/d with and without probe."""
    ratios = [
        Fraction(1, 30),
        Fraction(1, 13),
        Fraction(1, 7),
        Fraction(1, 3),
        Fraction(1, 2),
        Fraction(1, 1),
    ]
    source_entropy = math.log(16)  # Uniform over 16 source states.
    d_scale = Fraction(30)
    sweep: List[Dict[str, object]] = []
    for gd in ratios:
        n_star = crawford_sobel_max_words(gd)
        cuts, answers = crawford_sobel_partition(gd, n_star)
        mse = crawford_sobel_mse(gd, n_star)
        mi_floor = max(0.0, source_entropy - math.log(n_star))
        # Scale bias strictly monotonically with g/d (`bias = d_scale * g/d`).
        bias = gd * d_scale
        adequate_probe = 2 * bias
        no_probe_dist = strategic_distortion_penalty(bias, 0)
        with_probe_dist = strategic_distortion_penalty(bias, adequate_probe)
        sweep.append({
            "g_over_d": str(gd),
            "bias": str(bias),
            "max_words": n_star,
            "cuts": [str(c) for c in cuts],
            "answers": [str(a) for a in answers],
            "mse": str(mse),
            "mse_float": float(mse),
            "mi_loss_floor_nats": mi_floor,
            "no_probe_distortion": str(no_probe_dist),
            "with_probe_distortion": str(with_probe_dist),
            "collapsed_to_single_word": n_star == 1,
        })
    return {
        "regime": "D_strategic_conflict_sweep",
        "seed": seed,
        "sweep": sweep,
    }


def score_regime_e(seed: int = 505) -> Dict[str, object]:
    """Regime E (null control): Scrambled bijection world destroys compositionality.

    Even after fitting the best nominal root weights via coordinate ascent and keeping
    ground_cost at 1x (no extra 2x penalty), pure compositional loses to opaque niche and
    flat quotient because the remaining non-compositional exceptions require a full exception table.
    """
    roots, depth, mod_base = 3, 2, 9
    scrambled = build_scrambled_world(roots, depth, mod_base, seed)
    fitted_weights = fit_best_root_weights(scrambled, roots, mod_base)
    queries = all_queries(roots, depth)
    stream = queries * 30
    costs = evaluate_architectures(
        roots=roots, depth=depth, mod_base=mod_base,
        core_stream=stream, novel_stream=[],
        table=scrambled, root_weights=fitted_weights,
        drift_steps=0, shift_steps=0, bias=0, probe=0,
        cache_size=2,
        is_compositional=False,
    )
    return {
        "regime": "E_scrambled_null_control",
        "winner": winner_of(costs),
        "fitted_weights": fitted_weights,
        "costs": {k: v.as_dict() for k, v in costs.items()},
    }


def run_phase_map(seed_base: int = 100) -> Dict[str, object]:
    """Execute all 5 regimes deterministically and return structured results dict."""
    return {
        "benchmark": "compression-frontiers-v1/frontier1_phase_map",
        "provenance": "author-built-synthetic",
        "regimes": {
            "A": score_regime_a(seed_base + 1),
            "B": score_regime_b(seed_base + 102),
            "C": score_regime_c(seed_base + 203),
            "D": score_regime_d(seed_base + 304),
            "E": score_regime_e(seed_base + 405),
        },
    }
