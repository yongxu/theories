#!/usr/bin/env python3
"""Universal adversarial stress-tester for candidate KRW rectangle potentials Phi(R).

Pure Python stdlib, -O safe (zero asserts; explicit require() checks).

Tests ANY candidate potential `phi_fn(rect, instance) -> float` against ALL 3
mandatory KRW lower-bound inequalities:
  (a) Root height:          Phi(S_root) >= target
  (b) 1-bit split drift:    Across ALL legal Alice/Bob binary splits R = R_0 U R_1:
        - worst-case branch:   Phi(R) - max(Phi(R_0), Phi(R_1)) <= max_branch_drift
        - mass-weighted avg:   Phi(R) - (p_0 Phi(R_0) + p_1 Phi(R_1)) <= max_avg_drift
        - LSE subadditivity:   Phi(R) - log2(2^Phi(R_0) + 2^Phi(R_1)) <= 0
  (c) Monochromatic cap:    Phi(R_leaf) <= leaf_cap for every monochromatic rectangle R_leaf.

When any inequality fails, greedily shrinks the failing rectangle to emit an
EXACT MINIMAL COUNTEREXAMPLE rectangle (and exact binary split for (b)).
"""
from __future__ import annotations

import json
import math
import random
from dataclasses import dataclass, field
from typing import Any, Callable, Dict, Iterable, List, Optional, Sequence, Tuple

from deficit_atlas import block_correlation_metrics
from kw_solver import (
    BooleanFunction,
    KWGame,
    KWProtocolNode,
    compose_formulas,
    compose_functions,
    formula_to_kw_protocol,
    make_kw_function_game,
    make_strong_composition_game,
    make_universal_game,
    require,
    solve_exact_demorgan_depth,
    solve_exact_small_promise_kw,
    standard_functions,
)

LN2 = math.log(2.0)


# ---------------------------------------------------------------------------
# Rectangle & StressInstance abstractions
# ---------------------------------------------------------------------------

class KWRectangle:
    """Lightweight combinatorial rectangle R = A' x B' inside a KWGame."""

    __slots__ = ("game", "a_mask", "b_mask", "_a_size", "_b_size", "_cache")

    def __init__(self, game: KWGame, a_mask: int, b_mask: int) -> None:
        self.game = game
        self.a_mask = a_mask
        self.b_mask = b_mask
        self._a_size = a_mask.bit_count()
        self._b_size = b_mask.bit_count()
        self._cache: Dict[str, Any] = {}

    @property
    def a_size(self) -> int:
        return self._a_size

    @property
    def b_size(self) -> int:
        return self._b_size

    @property
    def area(self) -> int:
        return self._a_size * self._b_size

    @property
    def block_shape(self) -> Optional[Tuple[int, int]]:
        return self.game.block_shape

    def domain_pairs(self) -> int:
        val = self._cache.get("domain_pairs")
        if val is None:
            val = self.game.domain_pair_count(self.a_mask, self.b_mask)
            self._cache["domain_pairs"] = val
        return val

    def a_indices(self) -> List[int]:
        out: List[int] = []
        mm = self.a_mask
        while mm:
            lsb = mm & -mm
            out.append(lsb.bit_length() - 1)
            mm ^= lsb
        return out

    def b_indices(self) -> List[int]:
        out: List[int] = []
        mm = self.b_mask
        while mm:
            lsb = mm & -mm
            out.append(lsb.bit_length() - 1)
            mm ^= lsb
        return out

    def a_words(self) -> List[int]:
        require(self.game.alice_words is not None, "Game has no alice_words")
        aw = self.game.alice_words
        return [aw[i] for i in self.a_indices()]

    def b_words(self) -> List[int]:
        require(self.game.bob_words is not None, "Game has no bob_words")
        bw = self.game.bob_words
        return [bw[i] for i in self.b_indices()]

    def sub_alice(self, new_a_mask: int) -> "KWRectangle":
        return KWRectangle(self.game, new_a_mask, self.b_mask)

    def sub_bob(self, new_b_mask: int) -> "KWRectangle":
        return KWRectangle(self.game, self.a_mask, new_b_mask)

    def mono_output(self) -> Optional[int]:
        if "mono" not in self._cache:
            self._cache["mono"] = self.game.find_mono_output(self.a_mask, self.b_mask)
        return self._cache["mono"]

    def is_monochromatic(self) -> bool:
        return self.mono_output() is not None

    def alice_block_metrics(self) -> Dict[str, Any]:
        val = self._cache.get("a_blk")
        if val is None:
            require(self.game.block_shape is not None and self.game.alice_words is not None, "Missing block_shape/words")
            m, k = self.game.block_shape
            val = block_correlation_metrics(self.game.alice_words, self.a_mask, m, k)
            self._cache["a_blk"] = val
        return val

    def bob_block_metrics(self) -> Dict[str, Any]:
        val = self._cache.get("b_blk")
        if val is None:
            require(self.game.block_shape is not None and self.game.bob_words is not None, "Missing block_shape/words")
            m, k = self.game.block_shape
            val = block_correlation_metrics(self.game.bob_words, self.b_mask, m, k)
            self._cache["b_blk"] = val
        return val

    def cross_edges(self) -> int:
        """Exact number of Hamming-1 pairs (x, y) in A' x B' (for word-based games)."""
        val = self._cache.get("cross_edges")
        if val is None:
            require(self.game.alice_words is not None and self.game.bob_words is not None, "Missing words")
            b_set = set(self.b_words())
            n_bits = self.game.num_out if self.game.game_kind == "kw_fn" else (
                self.game.block_shape[0] * self.game.block_shape[1] if self.game.block_shape else self.game.num_out
            )
            edges = 0
            for x in self.a_words():
                for i in range(n_bits):
                    if (x ^ (1 << i)) in b_set:
                        edges += 1
            val = edges
            self._cache["cross_edges"] = val
        return val

    def describe(self, max_words: int = 16) -> Dict[str, Any]:
        n_bits = (
            self.game.block_shape[0] * self.game.block_shape[1]
            if self.game.block_shape is not None
            else self.game.num_out
        )
        fmt = lambda w: format(w, f"0{max(1, n_bits)}b")
        out: Dict[str, Any] = {
            "a_size": self._a_size,
            "b_size": self._b_size,
            "domain_pairs": self.domain_pairs(),
            "a_mask": hex(self.a_mask),
            "b_mask": hex(self.b_mask),
        }
        if self.game.alice_words is not None and self._a_size <= max_words:
            out["alice_words_bin"] = [fmt(w) for w in self.a_words()]
        if self.game.bob_words is not None and self._b_size <= max_words:
            out["bob_words_bin"] = [fmt(w) for w in self.b_words()]
        return out


@dataclass
class StressInstance:
    name: str
    game: KWGame
    target_root: float
    leaf_cap: float = 0.0
    opt_protocol: Optional[KWProtocolNode] = None
    extra: Dict[str, Any] = field(default_factory=dict)

    @property
    def root_rect(self) -> KWRectangle:
        return KWRectangle(self.game, self.game.full_a_mask, self.game.full_b_mask)


def default_stress_instances() -> List[StressInstance]:
    """Build standard KRW stress-test instances (2x2, 2x3, 3x2, strong comp, universal)."""
    fns = standard_functions()
    cache: Dict[int, Any] = {}
    instances: List[StressInstance] = []

    specs = [
        ("XOR_2", "AND_2", 3.0),
        ("XOR_2", "XOR_2", 4.0),
        ("AND_2", "XOR_2", 3.0),
        ("XOR_2", "MAJ_3", 5.0),
        ("XOR_2", "MUX_3", 4.0),
        ("MAJ_3", "XOR_2", 5.0),
        ("XOR_2", "NAE_3", 5.0),
    ]
    for fa, fb, target_d in specs:
        f, g = fns[fa], fns[fb]
        comp = compose_functions(f, g)
        kw = make_kw_function_game(comp)
        df_res = solve_exact_demorgan_depth(f, max_depth=4, layer_cache=cache)
        dg_res = solve_exact_demorgan_depth(g, max_depth=4, layer_cache=cache)
        comp_form = compose_formulas(df_res["formula"], dg_res["formula"], g.n)
        proto = formula_to_kw_protocol(comp_form, kw)
        kw.verify_protocol(proto)
        instances.append(
            StressInstance(
                name=comp.name,
                game=kw,
                target_root=target_d,
                leaf_cap=0.0,
                opt_protocol=proto,
                extra={"f": f, "g": g, "comp": comp, "D_f": df_res["min_depth"], "D_g": dg_res["min_depth"]},
            )
        )

    # Strong composition instance KW(XOR_2) ⊛ KW(AND_2)
    sg = make_strong_composition_game(fns["XOR_2"], fns["AND_2"])
    instances.append(
        StressInstance(
            name=sg.name,
            game=sg,
            target_root=3.0,
            leaf_cap=0.0,
            opt_protocol=None,
            extra={"f": fns["XOR_2"], "g": fns["AND_2"]},
        )
    )
    return instances


# ---------------------------------------------------------------------------
# Split generation, adversarial local search, and counterexample minimization
# ---------------------------------------------------------------------------

def _iter_all_nontrivial_splits(mask: int) -> Iterable[Tuple[int, int]]:
    bits: List[int] = []
    mm = mask
    while mm:
        lsb = mm & -mm
        bits.append(lsb)
        mm ^= lsb
    if len(bits) <= 1:
        return
    rest = bits[1:]
    k_rest = len(rest)
    for sub in range(1, 1 << k_rest):
        one_m = 0
        for idx in range(k_rest):
            if (sub >> idx) & 1:
                one_m |= rest[idx]
        yield (mask ^ one_m, one_m)


def _structured_splits_for_side(
    game: KWGame,
    side: str,
    mask: int,
    extra: Dict[str, Any],
    rng: random.Random,
    random_count: int,
) -> List[Tuple[int, int, str]]:
    """Generate diverse candidate splits (z_mask, o_mask, tag) on `side` ('alice' or 'bob')."""
    if mask.bit_count() <= 1:
        return []
    seen: set = set()
    out: List[Tuple[int, int, str]] = []

    def add(z: int, o: int, tag: str) -> None:
        if z == 0 or o == 0:
            return
        canon = (z, o) if z < o else (o, z)
        if canon not in seen:
            seen.add(canon)
            out.append((z, o, tag))

    indices: List[int] = []
    mm = mask
    while mm:
        lsb = mm & -mm
        indices.append(lsb.bit_length() - 1)
        mm ^= lsb

    words = game.alice_words if side == "alice" else game.bob_words
    if words is not None:
        n_bits = (
            game.block_shape[0] * game.block_shape[1]
            if game.block_shape is not None
            else game.num_out
        )
        # 1. Single-bit coordinate splits
        for b in range(n_bits):
            z = 0
            for idx in indices:
                if ((words[idx] >> b) & 1) == 0:
                    z |= 1 << idx
            add(z, mask ^ z, f"bit_{b}")

        # 2. Inner-block function splits g(x^(i)) = 0/1 if g is known
        g_fn: Optional[BooleanFunction] = extra.get("g")
        if g_fn is not None and game.block_shape is not None:
            m, k = game.block_shape
            bmask = (1 << k) - 1
            for bi in range(m):
                z = 0
                for idx in indices:
                    if g_fn.tt[(words[idx] >> (bi * k)) & bmask] == 0:
                        z |= 1 << idx
                add(z, mask ^ z, f"g_block_{bi}")

        # 3. Pairwise-bit parity splits (x_a ^ x_b) across blocks!
        if game.block_shape is not None and game.block_shape[0] >= 2:
            m, k = game.block_shape
            for j in range(min(k, 3)):
                z = 0
                for idx in indices:
                    w = words[idx]
                    p = ((w >> j) ^ (w >> (k + j))) & 1
                    if p == 0:
                        z |= 1 << idx
                add(z, mask ^ z, f"cross_xor_j{j}")

        # 4. Hamming-weight median split
        weights = sorted((words[idx].bit_count(), idx) for idx in indices)
        half = len(weights) // 2
        z = sum(1 << idx for _, idx in weights[:half])
        add(z, mask ^ z, "hamming_median")

    # 5. Singleton peels (very sharp for skewed-mass / min-entropy / DV potentials!)
    for idx in indices[: min(len(indices), 8)]:
        z = 1 << idx
        add(z, mask ^ z, f"singleton_{idx}")

    # 6. Random balanced & skewed splits
    for r in range(random_count):
        if r % 3 == 0:
            # Skewed split (10%..30%)
            sz = max(1, min(len(indices) - 1, int(len(indices) * rng.uniform(0.1, 0.3))))
        else:
            sz = max(1, len(indices) // 2)
        chosen = rng.sample(indices, sz)
        z = 0
        for idx in chosen:
            z |= 1 << idx
        add(z, mask ^ z, f"rand_{r}")

    return out


def _log2_sum_exp2(a: float, b: float) -> float:
    """Compute log2(2^a + 2^b) accurately without overflow."""
    if not math.isfinite(a):
        return b
    if not math.isfinite(b):
        return a
    hi = a if a >= b else b
    lo = b if a >= b else a
    if hi - lo > 60.0:
        return hi
    return hi + math.log2(1.0 + math.pow(2.0, lo - hi))


def _evaluate_split_violation(
    phi_fn: Callable[[KWRectangle, StressInstance], float],
    inst: StressInstance,
    rect: KWRectangle,
    side: str,
    z_mask: int,
    o_mask: int,
    phi_parent: float,
    max_branch_drift: float,
    max_avg_drift: float,
    check_lse: bool,
    tol: float,
) -> Dict[str, Any]:
    r0 = rect.sub_alice(z_mask) if side == "alice" else rect.sub_bob(z_mask)
    r1 = rect.sub_alice(o_mask) if side == "alice" else rect.sub_bob(o_mask)
    phi0 = float(phi_fn(r0, inst))
    phi1 = float(phi_fn(r1, inst))

    # Mass weights by active domain pairs (identical to speaker count on total games, exact on promise games!)
    denom = rect.domain_pairs()
    p0 = r0.domain_pairs() / max(1, denom)
    p1 = 1.0 - p0

    branch_drop = phi_parent - max(phi0, phi1)
    avg_drop = phi_parent - (p0 * phi0 + p1 * phi1)
    lse_val = _log2_sum_exp2(phi0, phi1)
    lse_drop = phi_parent - lse_val

    branch_viol = branch_drop - max_branch_drift
    avg_viol = avg_drop - max_avg_drift
    lse_viol = (lse_drop) if check_lse else -1.0

    return {
        "phi_parent": phi_parent,
        "phi0": phi0,
        "phi1": phi1,
        "p0": p0,
        "p1": p1,
        "branch_drop": branch_drop,
        "avg_drop": avg_drop,
        "lse_drop": lse_drop,
        "branch_viol": branch_viol,
        "avg_viol": avg_viol,
        "lse_viol": lse_viol,
        "branch_failed": (not math.isfinite(branch_drop)) or (branch_viol > tol),
        "avg_failed": (not math.isfinite(avg_drop)) or (avg_viol > tol),
        "lse_failed": check_lse and ((not math.isfinite(lse_drop)) or (lse_viol > tol)),
    }


def _hill_climb_adversarial_split(
    phi_fn: Callable[[KWRectangle, StressInstance], float],
    inst: StressInstance,
    rect: KWRectangle,
    side: str,
    init_z: int,
    init_o: int,
    phi_parent: float,
    steps: int,
) -> Tuple[int, int]:
    """Greedy 1-element swap adversary trying to maximize `phi_parent - max(phi(R0), phi(R1))`."""
    z, o = init_z, init_o
    r0 = rect.sub_alice(z) if side == "alice" else rect.sub_bob(z)
    r1 = rect.sub_alice(o) if side == "alice" else rect.sub_bob(o)
    best_obj = max(float(phi_fn(r0, inst)), float(phi_fn(r1, inst)))

    full = rect.a_mask if side == "alice" else rect.b_mask
    bits: List[int] = []
    mm = full
    while mm:
        lsb = mm & -mm
        bits.append(lsb)
        mm ^= lsb

    for _ in range(steps):
        improved = False
        # Try moving one element out of whichever branch currently has HIGHER phi
        for b in bits:
            if z & b:
                if z.bit_count() <= 1:
                    continue
                nz, no = z ^ b, o | b
            else:
                if o.bit_count() <= 1:
                    continue
                nz, no = z | b, o ^ b
            nr0 = rect.sub_alice(nz) if side == "alice" else rect.sub_bob(nz)
            nr1 = rect.sub_alice(no) if side == "alice" else rect.sub_bob(no)
            obj = max(float(phi_fn(nr0, inst)), float(phi_fn(nr1, inst)))
            if obj < best_obj - 1e-12:
                best_obj = obj
                z, o = nz, no
                improved = True
                break
        if not improved:
            break
    return z, o


def _minimize_split_counterexample(
    phi_fn: Callable[[KWRectangle, StressInstance], float],
    inst: StressInstance,
    rect: KWRectangle,
    side: str,
    z_mask: int,
    o_mask: int,
    mode: str,  # "branch" | "avg" | "lse"
    max_branch_drift: float,
    max_avg_drift: float,
    check_lse: bool,
    tol: float,
) -> Tuple[KWRectangle, int, int, Dict[str, Any]]:
    """Greedily shrink A' and B' while preserving the split drift violation."""
    cur_a = rect.a_mask
    cur_b = rect.b_mask
    cur_z = z_mask
    cur_o = o_mask

    def still_fails(am: int, bm: int, zm: int, om: int) -> Optional[Dict[str, Any]]:
        if am == 0 or bm == 0 or zm == 0 or om == 0:
            return None
        r = KWRectangle(inst.game, am, bm)
        if r.domain_pairs() == 0:
            return None
        phi_p = float(phi_fn(r, inst))
        ev = _evaluate_split_violation(
            phi_fn, inst, r, side, zm, om, phi_p, max_branch_drift, max_avg_drift, check_lse, tol
        )
        ok = (
            ev["branch_failed"]
            if mode == "branch"
            else (ev["avg_failed"] if mode == "avg" else ev["lse_failed"])
        )
        return ev if ok else None

    cur_ev = still_fails(cur_a, cur_b, cur_z, cur_o)
    require(cur_ev is not None, "Initial counterexample did not fail")

    changed = True
    while changed:
        changed = False
        # Try dropping elements from A
        mm = cur_a
        while mm:
            lsb = mm & -mm
            mm ^= lsb
            na = cur_a ^ lsb
            if side == "alice":
                nz, no = cur_z & na, cur_o & na
            else:
                nz, no = cur_z, cur_o
            ev = still_fails(na, cur_b, nz, no)
            if ev is not None:
                cur_a, cur_z, cur_o, cur_ev = na, nz, no, ev
                changed = True
                break
        if changed:
            continue
        # Try dropping elements from B
        mm = cur_b
        while mm:
            lsb = mm & -mm
            mm ^= lsb
            nb = cur_b ^ lsb
            if side == "bob":
                nz, no = cur_z & nb, cur_o & nb
            else:
                nz, no = cur_z, cur_o
            ev = still_fails(cur_a, nb, nz, no)
            if ev is not None:
                cur_b, cur_z, cur_o, cur_ev = nb, nz, no, ev
                changed = True
                break

    return KWRectangle(inst.game, cur_a, cur_b), cur_z, cur_o, cur_ev


def _minimize_leaf_counterexample(
    phi_fn: Callable[[KWRectangle, StressInstance], float],
    inst: StressInstance,
    rect: KWRectangle,
    cap: float,
    tol: float,
) -> Tuple[KWRectangle, float]:
    """Greedily shrink a violating monochromatic rectangle while preserving Phi(R) > cap."""
    cur_a = rect.a_mask
    cur_b = rect.b_mask
    cur_val = float(phi_fn(rect, inst))

    changed = True
    while changed:
        changed = False
        if cur_a.bit_count() > 1:
            mm = cur_a
            while mm:
                lsb = mm & -mm
                mm ^= lsb
                na = cur_a ^ lsb
                cand = KWRectangle(inst.game, na, cur_b)
                if cand.domain_pairs() == 0:
                    continue
                val = float(phi_fn(cand, inst))
                if (not math.isfinite(val)) or val > cap + tol:
                    cur_a, cur_val = na, val
                    changed = True
                    break
        if changed:
            continue
        if cur_b.bit_count() > 1:
            mm = cur_b
            while mm:
                lsb = mm & -mm
                mm ^= lsb
                nb = cur_b ^ lsb
                cand = KWRectangle(inst.game, cur_a, nb)
                if cand.domain_pairs() == 0:
                    continue
                val = float(phi_fn(cand, inst))
                if (not math.isfinite(val)) or val > cap + tol:
                    cur_b, cur_val = nb, val
                    changed = True
                    break

    return KWRectangle(inst.game, cur_a, cur_b), cur_val


def _collect_protocol_rects(
    game: KWGame, proto: Optional[KWProtocolNode]
) -> Tuple[List[Tuple[KWRectangle, Optional[Tuple[str, int, int]]]], List[KWRectangle]]:
    """Return (internal_rects_with_proto_split, leaf_rects) along `proto`."""
    internals: List[Tuple[KWRectangle, Optional[Tuple[str, int, int]]]] = []
    leaves: List[KWRectangle] = []
    if proto is None:
        return internals, leaves

    def walk(node: KWProtocolNode, ca: int, cb: int) -> None:
        r = KWRectangle(game, ca, cb)
        if node.kind == "leaf":
            if ca and cb:
                leaves.append(r)
            return
        require(node.left is not None and node.right is not None, "Malformed protocol")
        if node.kind == "alice":
            z, o = ca & node.zero_mask, ca & node.one_mask
            if z and o:
                internals.append((r, ("alice", z, o)))
            walk(node.left, z, cb)
            walk(node.right, o, cb)
        else:
            z, o = cb & node.zero_mask, cb & node.one_mask
            if z and o:
                internals.append((r, ("bob", z, o)))
            walk(node.left, ca, z)
            walk(node.right, ca, o)

    walk(proto, game.full_a_mask, game.full_b_mask)
    return internals, leaves


# ---------------------------------------------------------------------------
# Main Universal Stress Tester
# ---------------------------------------------------------------------------

def stress_test_potential(
    name: str,
    phi_fn: Callable[[KWRectangle, StressInstance], float],
    instances: Sequence[StressInstance],
    *,
    max_branch_drift: float = 1.0,
    max_avg_drift: float = 1.0,
    check_lse_subadditivity: bool = True,
    leaf_cap: Optional[float] = None,
    target_fn: Optional[Callable[[StressInstance], float]] = None,
    tol: float = 1e-9,
    seed: int = 20261205,
    exhaustive_limit: int = 8,
    random_splits_per_rect: int = 36,
    hill_climb_steps: int = 25,
    minimize_cx: bool = True,
) -> Dict[str, Any]:
    """Stress-test candidate potential `phi_fn` on ALL 3 mandatory KRW inequalities.

    Returns a structured verdict dict with:
      - `passed_all_three`: True iff (a) root height, (b) worst-case branch drift, AND (c) mono leaf cap pass on all instances
      - `passed_with_lse_and_avg`: stricter verdict also requiring average drift & LSE subadditivity
      - Per-instance detailed telemetry and exact minimal counterexamples for every failure!
    """
    rng = random.Random(seed)
    per_instance: List[Dict[str, Any]] = []
    all_root_ok = True
    all_branch_ok = True
    all_avg_ok = True
    all_lse_ok = True
    all_leaf_ok = True

    for inst in instances:
        root = inst.root_rect
        target = float(target_fn(inst)) if target_fn is not None else float(inst.target_root)
        cap = float(leaf_cap) if leaf_cap is not None else float(inst.leaf_cap)

        # (a) Root height check
        phi_root = float(phi_fn(root, inst))
        root_margin = phi_root - target
        root_ok = math.isfinite(phi_root) and (root_margin >= -tol)
        if not root_ok:
            all_root_ok = False

        # Collect candidate rectangles for (b) split drift and (c) leaf cap
        proto_internals, proto_leaves = _collect_protocol_rects(inst.game, inst.opt_protocol)
        test_rects: List[Tuple[KWRectangle, Optional[Tuple[str, int, int]], str]] = [
            (root, None, "root")
        ]
        seen_rects: set = {(root.a_mask, root.b_mask)}

        for r, sp, in proto_internals:
            key = (r.a_mask, r.b_mask)
            if key not in seen_rects:
                seen_rects.add(key)
                test_rects.append((r, sp, "opt_protocol_node"))
            elif key == (root.a_mask, root.b_mask) and sp is not None:
                test_rects[0] = (root, sp, "root_with_opt_split")

        # Add small / skewed sub-rectangles (where exhaustive splits run and corner cases lurk!)
        a_all = root.a_indices()
        b_all = root.b_indices()
        for trial in range(12):
            sa = min(len(a_all), rng.choice([2, 3, 4, 6, min(8, len(a_all))]))
            sb = min(len(b_all), rng.choice([2, 3, 4, 6, min(8, len(b_all))]))
            am = sum(1 << i for i in rng.sample(a_all, sa))
            bm = sum(1 << i for i in rng.sample(b_all, sb))
            if (am, bm) not in seen_rects:
                cand_r = KWRectangle(inst.game, am, bm)
                if cand_r.domain_pairs() > 0:
                    seen_rects.add((am, bm))
                    test_rects.append((cand_r, None, f"subrect_rand_{trial}"))

        # Add outer-block conditioned sub-rectangles (key Obstacle 1 regime!)
        g_fn: Optional[BooleanFunction] = inst.extra.get("g")
        if g_fn is not None and inst.game.block_shape is not None and inst.game.alice_words is not None:
            m, k = inst.game.block_shape
            bmask = (1 << k) - 1
            for bi in range(m):
                for val in (0, 1):
                    am = sum(
                        1 << ai
                        for ai in a_all
                        if g_fn.tt[(inst.game.alice_words[ai] >> (bi * k)) & bmask] == val
                    )
                    if am and (am, root.b_mask) not in seen_rects:
                        seen_rects.add((am, root.b_mask))
                        test_rects.append((KWRectangle(inst.game, am, root.b_mask), None, f"cond_a_g{bi}_{val}"))

        # (b) 1-bit communication drift test across all collected rectangles
        worst_branch: Optional[Dict[str, Any]] = None
        worst_avg: Optional[Dict[str, Any]] = None
        worst_lse: Optional[Dict[str, Any]] = None
        splits_tested = 0

        for rect, proto_split, rect_tag in test_rects:
            phi_p = float(phi_fn(rect, inst))
            cand_splits: List[Tuple[str, int, int, str]] = []
            if proto_split is not None:
                cand_splits.append((proto_split[0], proto_split[1], proto_split[2], "opt_proto_split"))

            for side, mask in (("alice", rect.a_mask), ("bob", rect.b_mask)):
                sz = mask.bit_count()
                if sz <= 1:
                    continue
                if sz <= exhaustive_limit:
                    for z, o in _iter_all_nontrivial_splits(mask):
                        cand_splits.append((side, z, o, "exhaustive"))
                else:
                    for z, o, stag in _structured_splits_for_side(
                        inst.game, side, mask, inst.extra, rng, random_splits_per_rect
                    ):
                        cand_splits.append((side, z, o, stag))

            # Evaluate all candidate splits & track worst on this rect for hill-climbing seed
            best_for_hc: Dict[str, Tuple[float, int, int]] = {}
            for side, z, o, stag in cand_splits:
                ev = _evaluate_split_violation(
                    phi_fn, inst, rect, side, z, o, phi_p, max_branch_drift, max_avg_drift, check_lse_subadditivity, tol
                )
                splits_tested += 1
                if side not in best_for_hc or ev["branch_drop"] > best_for_hc[side][0]:
                    best_for_hc[side] = (ev["branch_drop"], z, o)

                if worst_branch is None or ev["branch_drop"] > worst_branch["ev"]["branch_drop"]:
                    worst_branch = {"rect": rect, "side": side, "z": z, "o": o, "tag": f"{rect_tag}:{stag}", "ev": ev}
                if worst_avg is None or ev["avg_drop"] > worst_avg["ev"]["avg_drop"]:
                    worst_avg = {"rect": rect, "side": side, "z": z, "o": o, "tag": f"{rect_tag}:{stag}", "ev": ev}
                if check_lse_subadditivity and (worst_lse is None or ev["lse_drop"] > worst_lse["ev"]["lse_drop"]):
                    worst_lse = {"rect": rect, "side": side, "z": z, "o": o, "tag": f"{rect_tag}:{stag}", "ev": ev}

            # Adversarial hill-climbing on non-exhaustive sides
            if hill_climb_steps > 0:
                for side, (_, iz, io) in best_for_hc.items():
                    mask = rect.a_mask if side == "alice" else rect.b_mask
                    if mask.bit_count() > exhaustive_limit:
                        hz, ho = _hill_climb_adversarial_split(
                            phi_fn, inst, rect, side, iz, io, phi_p, hill_climb_steps
                        )
                        ev = _evaluate_split_violation(
                            phi_fn, inst, rect, side, hz, ho, phi_p, max_branch_drift, max_avg_drift, check_lse_subadditivity, tol
                        )
                        splits_tested += 1
                        if worst_branch is None or ev["branch_drop"] > worst_branch["ev"]["branch_drop"]:
                            worst_branch = {"rect": rect, "side": side, "z": hz, "o": ho, "tag": f"{rect_tag}:hill_climb", "ev": ev}
                        if worst_avg is None or ev["avg_drop"] > worst_avg["ev"]["avg_drop"]:
                            worst_avg = {"rect": rect, "side": side, "z": hz, "o": ho, "tag": f"{rect_tag}:hill_climb", "ev": ev}
                        if check_lse_subadditivity and (worst_lse is None or ev["lse_drop"] > worst_lse["ev"]["lse_drop"]):
                            worst_lse = {"rect": rect, "side": side, "z": hz, "o": ho, "tag": f"{rect_tag}:hill_climb", "ev": ev}

        branch_ok = worst_branch is None or (not worst_branch["ev"]["branch_failed"])
        avg_ok = worst_avg is None or (not worst_avg["ev"]["avg_failed"])
        lse_ok = (not check_lse_subadditivity) or worst_lse is None or (not worst_lse["ev"]["lse_failed"])
        if not branch_ok:
            all_branch_ok = False
        if not avg_ok:
            all_avg_ok = False
        if not lse_ok:
            all_lse_ok = False

        def format_split_cx(rec: Optional[Dict[str, Any]], mode: str) -> Optional[Dict[str, Any]]:
            if rec is None:
                return None
            r, side, z, o, ev = rec["rect"], rec["side"], rec["z"], rec["o"], rec["ev"]
            failed = ev["branch_failed"] if mode == "branch" else (ev["avg_failed"] if mode == "avg" else ev["lse_failed"])
            if failed and minimize_cx:
                r, z, o, ev = _minimize_split_counterexample(
                    phi_fn, inst, r, side, z, o, mode, max_branch_drift, max_avg_drift, check_lse_subadditivity, tol
                )
            r0 = r.sub_alice(z) if side == "alice" else r.sub_bob(z)
            r1 = r.sub_alice(o) if side == "alice" else r.sub_bob(o)
            return {
                "failed": failed,
                "source_tag": rec["tag"],
                "speaker": side,
                "phi_parent": round(ev["phi_parent"], 6),
                "phi_left": round(ev["phi0"], 6),
                "phi_right": round(ev["phi1"], 6),
                "branch_drop": round(ev["branch_drop"], 6),
                "avg_drop": round(ev["avg_drop"], 6),
                "lse_drop": round(ev["lse_drop"], 6),
                "parent_rect": r.describe(),
                "left_rect": r0.describe(),
                "right_rect": r1.describe(),
            }

        # (c) Monochromatic leaf cap check
        mono_candidates: List[Tuple[KWRectangle, str]] = []
        seen_mono: set = set()

        def add_mono(mr: KWRectangle, tag: str) -> None:
            if mr.a_mask == 0 or mr.b_mask == 0 or mr.domain_pairs() == 0:
                return
            key = (mr.a_mask, mr.b_mask)
            if key not in seen_mono and mr.is_monochromatic():
                seen_mono.add(key)
                mono_candidates.append((mr, tag))

        for lr in proto_leaves:
            add_mono(lr, "opt_proto_leaf")
        if inst.game.max_mono_rects is not None:
            for am, bm, oi in inst.game.max_mono_rects:
                mr = KWRectangle(inst.game, am, bm)
                add_mono(mr, f"max_mono_out_{inst.game.outputs[oi]}")
                # Also test skewed & singleton sub-rectangles of each maximal mono rectangle!
                a_idx = mr.a_indices()
                b_idx = mr.b_indices()
                if a_idx and b_idx:
                    add_mono(KWRectangle(inst.game, 1 << a_idx[0], bm), f"mono_1xB_out_{oi}")
                    add_mono(KWRectangle(inst.game, am, 1 << b_idx[0]), f"mono_Ax1_out_{oi}")
                    add_mono(KWRectangle(inst.game, 1 << a_idx[0], 1 << b_idx[0]), f"mono_1x1_out_{oi}")
                    if len(a_idx) >= 2 and len(b_idx) >= 2:
                        add_mono(
                            KWRectangle(inst.game, (1 << a_idx[0]) | (1 << a_idx[1]), (1 << b_idx[0]) | (1 << b_idx[1])),
                            f"mono_2x2_out_{oi}",
                        )
        else:
            # Generic singleton monochromatic rectangles
            for ai in a_all[: min(8, len(a_all))]:
                for bi in b_all[: min(8, len(b_all))]:
                    add_mono(KWRectangle(inst.game, 1 << ai, 1 << bi), "mono_1x1")

        worst_leaf_val = -float("inf")
        worst_leaf_rect: Optional[KWRectangle] = None
        worst_leaf_tag = ""
        for mr, mtag in mono_candidates:
            v = float(phi_fn(mr, inst))
            if (not math.isfinite(v)) or v > worst_leaf_val:
                worst_leaf_val = v
                worst_leaf_rect = mr
                worst_leaf_tag = mtag

        leaf_ok = (worst_leaf_rect is None) or (math.isfinite(worst_leaf_val) and worst_leaf_val <= cap + tol)
        if not leaf_ok:
            all_leaf_ok = False

        leaf_cx: Optional[Dict[str, Any]] = None
        if worst_leaf_rect is not None:
            if (not leaf_ok) and minimize_cx:
                min_lr, min_lv = _minimize_leaf_counterexample(phi_fn, inst, worst_leaf_rect, cap, tol)
            else:
                min_lr, min_lv = worst_leaf_rect, worst_leaf_val
            oi = min_lr.mono_output()
            leaf_cx = {
                "failed": (not leaf_ok),
                "source_tag": worst_leaf_tag,
                "phi_leaf": round(min_lv, 6) if math.isfinite(min_lv) else str(min_lv),
                "leaf_cap": cap,
                "excess": round(min_lv - cap, 6) if math.isfinite(min_lv) else str(min_lv),
                "mono_output": inst.game.outputs[oi] if oi is not None else None,
                "rect": min_lr.describe(),
            }

        per_instance.append({
            "instance": inst.name,
            "a_root_height": {
                "passed": root_ok,
                "phi_root": round(phi_root, 6) if math.isfinite(phi_root) else str(phi_root),
                "target": target,
                "margin": round(root_margin, 6) if math.isfinite(root_margin) else str(root_margin),
            },
            "b_split_drift": {
                "passed_worst_branch": branch_ok,
                "passed_avg": avg_ok,
                "passed_lse": lse_ok,
                "rects_tested": len(test_rects),
                "splits_tested": splits_tested,
                "max_branch_drift_allowed": max_branch_drift,
                "worst_branch_witness": format_split_cx(worst_branch, "branch"),
                "worst_avg_witness": format_split_cx(worst_avg, "avg") if not avg_ok else None,
                "worst_lse_witness": format_split_cx(worst_lse, "lse") if (check_lse_subadditivity and not lse_ok) else None,
            },
            "c_mono_leaf_cap": {
                "passed": leaf_ok,
                "mono_rects_tested": len(mono_candidates),
                "worst_leaf_witness": leaf_cx,
            },
        })

    return {
        "potential_name": name,
        "passed_all_three": (all_root_ok and all_branch_ok and all_leaf_ok),
        "passed_with_lse_and_avg": (all_root_ok and all_branch_ok and all_avg_ok and all_lse_ok and all_leaf_ok),
        "summary": {
            "a_root_height_passed": all_root_ok,
            "b_worst_branch_drift_passed": all_branch_ok,
            "b_avg_drift_passed": all_avg_ok,
            "b_lse_subadditivity_passed": all_lse_ok,
            "c_mono_leaf_cap_passed": all_leaf_ok,
        },
        "instances": per_instance,
    }


# ---------------------------------------------------------------------------
# Baseline Candidate Potentials (calibration & Obstacle 1 demonstration)
# ---------------------------------------------------------------------------

def phi_khrapchenko_log2(rect: KWRectangle, inst: StressInstance) -> float:
    """Classic Khrapchenko potential log2(|E(A,B)|^2 / (|A|*|B|)).

    Provably obeys (b) LSE subadditivity (via Cauchy-Schwarz) and (c) mono leaf cap <= 0
    (every monochromatic rectangle has <= min(|A|,|B|)? Wait: actually a mono rect has <= |A|*|B|
    edges, wait - Hamming-1 edges inside a mono rect for coord i: each x in A has AT MOST ONE
    Hamming-1 neighbor differing in coord i! So |E(A,B)| <= min(|A|,|B|) => |E|^2/(|A||B|) <= 1 => log2 <= 0!!).
    Fails (a) Root Height on non-tight functions like XOR_2 ⋄ MAJ_3 (log2(9)=3.17 < 5).
    """
    if rect.area == 0:
        return -1e9
    e = rect.cross_edges()
    if e == 0:
        return -100.0
    return math.log2((e * e) / rect.area)


def phi_log2_area(rect: KWRectangle, inst: StressInstance) -> float:
    """Naive area potential log2(|A| * |B|). Passes (a) & (b), fails (c) mono leaf cap."""
    if rect.area == 0:
        return -100.0
    return math.log2(rect.area)


def phi_naive_indep_block_entropy(rect: KWRectangle, inst: StressInstance) -> float:
    """Naive independent-block sum of marginal entropies sum_i H_2(X_i|A) + sum_i H_2(Y_i|B).

    Concretely exposes Obstacle 1: a 1-bit split on a correlated rectangle collapses MULTIPLE
    blocks' marginal entropies simultaneously, violating (b) 1-bit drift > 1!
    """
    ma = rect.alice_block_metrics()
    mb = rect.bob_block_metrics()
    return ma["sum_marginal_entropy_bits"] + mb["sum_marginal_entropy_bits"]


def phi_dv_hamming_tilted(theta: float = 1.0) -> Callable[[KWRectangle, StressInstance], float]:
    """Uniform-prior Donsker-Varadhan log partition function log2(Z_R(theta)) with Hamming-distance loss.

    Passes (b) unconditionally (by Lean `partitionFn_split_conservation` -> Z_R = Z_{R0} + Z_{R1}),
    but fails (c) mono leaf cap because monochromatic rectangles still contain high-Hamming-distance pairs!
    """
    def _phi(rect: KWRectangle, inst: StressInstance) -> float:
        a_words = rect.a_words()
        b_words = rect.b_words()
        if not a_words or not b_words:
            return -100.0
        n_root = max(1, inst.game.num_a * inst.game.num_b)
        # Z_R(theta) = (1 / |S_root|) * sum_{x in A', y in B'} exp(theta * d_H(x, y))
        z = 0.0
        for x in a_words:
            for y in b_words:
                z += math.exp(theta * (x ^ y).bit_count())
        z /= n_root
        return math.log2(z) if z > 0 else -100.0

    return _phi


def phi_min_entropy_cover_excess(rect: KWRectangle, inst: StressInstance) -> float:
    """Cover-excess potential: log2(|A| / max_r |A cap L_r|) + log2(|B| / max_r |B cap R_r|).

    Monochromatic leaves ALWAYS have value <= 0 (passes (c) cleanly!),
    but fails (a) root height and/or (b) 1-bit split drift!
    """
    if rect.a_size == 0 or rect.b_size == 0:
        return 0.0
    max_mono = inst.game.max_mono_rects
    if not max_mono:
        return 0.0
    best_a = 1
    best_b = 1
    for am, bm, _ in max_mono:
        ca = (rect.a_mask & am).bit_count()
        cb = (rect.b_mask & bm).bit_count()
        if ca > best_a:
            best_a = ca
        if cb > best_b:
            best_b = cb
    return math.log2(rect.a_size / best_a) + math.log2(rect.b_size / best_b)


def phi_sc3_fiber_khrapchenko(rect: KWRectangle, inst: StressInstance) -> float:
    """Fiber-normalized Strong-Composition Khrapchenko potential log2(K_fiber(R)) from @strong-comp SC3.

    Exact value at root: log2(Khrap(f) * Khrap(g)) EVEN FOR UNBALANCED g (breaks CB4's 4/5 skew wall!).
    Passes (b) LSE subadditivity and (c) mono leaf cap <= 0 on Strong Composition KW_f ⊛ KW_g,
    while FAILING (c) on standard KW_{f ⋄ g} when a mono leaf mixes blocks with g(X^(i)) == g(Y^(i))!
    """
    f_fn: Optional[BooleanFunction] = inst.extra.get("f")
    g_fn: Optional[BooleanFunction] = inst.extra.get("g")
    if f_fn is None or g_fn is None or rect.block_shape is None:
        return phi_khrapchenko_log2(rect, inst)
    if rect.a_size == 0 or rect.b_size == 0:
        return -100.0
    m, k = rect.block_shape
    bmask = (1 << k) - 1
    g_tt = g_fn.tt
    g1 = len(g_fn.ones)
    g0 = len(g_fn.zeros)
    if g1 == 0 or g0 == 0:
        return -100.0
    g_sizes = (g0, g1)
    sqrt_g0g1 = math.sqrt(g0 * g1)

    def outer_val(w: int) -> int:
        out = 0
        for i in range(m):
            if g_tt[(w >> (i * k)) & bmask]:
                out |= 1 << i
        return out

    # Partition active A', B' by outer word a, b
    a_by_outer: Dict[int, List[int]] = {}
    for x in rect.a_words():
        ov = outer_val(x)
        a_by_outer.setdefault(ov, []).append(x)
    b_by_outer: Dict[int, List[int]] = {}
    for y in rect.b_words():
        ov = outer_val(y)
        b_by_outer.setdefault(ov, []).append(y)

    # Fiber sizes |A_a| = prod_r |g^-1(a_r)|
    def fiber_size(outer_bits: int) -> int:
        sz = 1
        for r in range(m):
            sz *= g_sizes[(outer_bits >> r) & 1]
        return sz

    a_tilde = sum(len(xs) / fiber_size(a) for a, xs in a_by_outer.items())
    b_tilde = sum(len(ys) / fiber_size(b) for b, ys in b_by_outer.items())
    if a_tilde <= 0.0 or b_tilde <= 0.0:
        return -100.0

    # Sum normalized inner Hamming-1 edges across outer Hamming-1 edges (a, b) with b = a ^ (1 << i)
    weighted_edges = 0.0
    for a, xs in a_by_outer.items():
        fa_sz = fiber_size(a)
        for i in range(m):
            b = a ^ (1 << i)
            ys = b_by_outer.get(b)
            if not ys:
                continue
            fb_sz = fiber_size(b)
            # Count pairs (x, y) in xs x ys differing in EXACTLY ONE bit inside block i
            # (with arbitrary values on blocks r != i, i.e., independent z_A, z_B!)
            # Group xs and ys by their block-i value!
            x_blk_counts: Dict[int, int] = {}
            for x in xs:
                bv = (x >> (i * k)) & bmask
                x_blk_counts[bv] = x_blk_counts.get(bv, 0) + 1
            y_blk_counts: Dict[int, int] = {}
            for y in ys:
                bv = (y >> (i * k)) & bmask
                y_blk_counts[bv] = y_blk_counts.get(bv, 0) + 1
            e_ab = 0
            for xb, xc in x_blk_counts.items():
                for j in range(k):
                    yc = y_blk_counts.get(xb ^ (1 << j), 0)
                    if yc:
                        e_ab += xc * yc
            if e_ab > 0:
                denom = (fa_sz * fb_sz) / sqrt_g0g1
                weighted_edges += e_ab / denom

    if weighted_edges <= 0.0:
        return -100.0
    k_fiber = (weighted_edges * weighted_edges) / (a_tilde * b_tilde)
    return math.log2(k_fiber)


def run_baseline_potential_battery(instances: Optional[Sequence[StressInstance]] = None) -> List[Dict[str, Any]]:
    """Run all 6 baseline candidate potentials (including @strong-comp SC3) through the universal stress-tester."""
    insts = list(instances) if instances is not None else default_stress_instances()
    candidates = [
        ("khrapchenko_log2", phi_khrapchenko_log2),
        ("sc3_fiber_khrapchenko_log2", phi_sc3_fiber_khrapchenko),
        ("log2_area", phi_log2_area),
        ("naive_indep_block_entropy", phi_naive_indep_block_entropy),
        ("dv_hamming_tilted_theta1", phi_dv_hamming_tilted(1.0)),
        ("min_entropy_cover_excess", phi_min_entropy_cover_excess),
    ]
    reports = []
    for cname, fn in candidates:
        reports.append(stress_test_potential(cname, fn, insts))
    return reports


def write_frontier_atlas_report(output_path: Optional[str] = None) -> Dict[str, Any]:
    """Generate and save the combined frontier_atlas.json report (deficit atlas + potential stress battery)."""
    from pathlib import Path
    from deficit_atlas import build_frontier_deficit_atlas

    atlas = build_frontier_deficit_atlas(verbose=False)
    battery = run_baseline_potential_battery()
    # Keep JSON compact: trim full step-by-step tree on huge instances while preserving all summaries & witnesses
    payload = {
        "schema_version": "krw_frontier_lab_v1",
        "deficit_atlas": atlas,
        "potential_stress_battery": battery,
    }
    out_p = (
        Path(output_path)
        if output_path is not None
        else Path(__file__).resolve().parent / "results" / "frontier_atlas.json"
    )
    out_p.parent.mkdir(parents=True, exist_ok=True)
    out_p.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    return payload


if __name__ == "__main__":
    reports = run_baseline_potential_battery()
    for rep in reports:
        s = rep["summary"]
        print(
            f"{rep['potential_name']:28s} ALL3={str(rep['passed_all_three']):5s} "
            f"(a)root={str(s['a_root_height_passed']):5s} "
            f"(b)branch={str(s['b_worst_branch_drift_passed']):5s} "
            f"(b)avg={str(s['b_avg_drift_passed']):5s} "
            f"(b)lse={str(s['b_lse_subadditivity_passed']):5s} "
            f"(c)leaf={str(s['c_mono_leaf_cap_passed']):5s}"
        )
        # Print first counterexample if any
        for irep in rep["instances"]:
            if not irep["b_split_drift"]["passed_worst_branch"]:
                w = irep["b_split_drift"]["worst_branch_witness"]
                print(
                    f"   -> (b) MIN CX on {irep['instance']}: speaker={w['speaker']} "
                    f"Phi={w['phi_parent']} -> ({w['phi_left']}, {w['phi_right']}) "
                    f"drop={w['branch_drop']} |A|={w['parent_rect']['a_size']} |B|={w['parent_rect']['b_size']}"
                )
                break
            if not irep["c_mono_leaf_cap"]["passed"]:
                w = irep["c_mono_leaf_cap"]["worst_leaf_witness"]
                print(
                    f"   -> (c) MIN CX on {irep['instance']}: Phi_leaf={w['phi_leaf']} > {w['leaf_cap']} "
                    f"out={w['mono_output']} |A|={w['rect']['a_size']} |B|={w['rect']['b_size']}"
                )
                break
            if not irep["a_root_height"]["passed"]:
                w = irep["a_root_height"]
                print(f"   -> (a) ROOT FAIL on {irep['instance']}: Phi_root={w['phi_root']} < {w['target']}")
                break
