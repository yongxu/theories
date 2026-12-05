#!/usr/bin/env python3
"""Simulation engine for `t3_frustration_gluing` (`HA2-T3`, `v1.0.0`).

Pure standard library, deterministic per seed, `-O`-safe (every check goes through `require`).

Four families, one per pre-registered hypothesis:

* `evaluate_cycle`           -- H-T3-1: a real holonomy `h` spread over a cycle of `L` edges.
* `evaluate_graph_instance`  -- H-T3-2: parity constraints on random 3-regular graphs.
* `evaluate_interpolation`, `evaluate_cycle_interpolation`
                             -- H-T3-3: mean-field midpoint of two exact ground states, on
                                cubic graphs and on odd-holonomy cycles.
* `evaluate_block_ring`      -- H-T3-4 / WALL-T3: greedy descent against cluster moves on a
                                frustrated block ring, with a bounded-cluster failure arm.

A parity constraint on an edge `(u, v)` with defect `d` reads `x[u] XOR x[v] == d`; the energy
of an assignment is the number of edges whose constraint is not met.
"""
from __future__ import annotations

import math
import random
import sys

sys.dont_write_bytecode = True

CYCLE_LENGTHS = (3, 5, 7, 12, 19, 31)
GRAPH_N = 14
GRAPH_DEGREE = 3
RING_BLOCKS = 13
BLOCK_SIZE = 5
GRAPH_ARMS = ("gauge_planted", "antiferro", "random_sign")
RING_ARMS = ("greedy_single_flip", "cluster_full", "cluster_bounded_J1")
GROUND_STATE_CAP = 600
TOL = 1e-9


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


def sub_rng(seed: int, stream: int) -> random.Random:
    """An independent deterministic stream for one purpose of one seed."""
    return random.Random(seed * 1000003 + stream)


def popcount(mask: int) -> int:
    return bin(mask).count("1")


# ---------------------------------------------------------------------------------------------
# H-T3-1: a real holonomy spread over a cycle of L edges
# ---------------------------------------------------------------------------------------------

def seed_holonomy(seed: int) -> float:
    """The holonomy of a seed: one draw, shared by every cycle length (paired design)."""
    rng = sub_rng(seed, 11)
    magnitude = rng.uniform(0.5, 3.0)
    return -magnitude if rng.random() < 0.5 else magnitude


def closing_vector(rng: random.Random, length: int, holonomy: float) -> list[float]:
    """Gaussian step errors shifted so that they sum to the holonomy."""
    raw = [rng.gauss(0.0, 1.0) for _ in range(length)]
    shift = (holonomy - math.fsum(raw)) / length
    return [x + shift for x in raw]


def worst_edge(errors: list[float]) -> float:
    return max(abs(x) for x in errors)


def equalize_descent(errors: list[float], steps: int) -> tuple[list[float], float]:
    """Closure-preserving descent: average the largest and the smallest step error.

    Returns the final vector and the lowest worst-edge error seen on the way.
    """
    e = list(errors)
    lowest = worst_edge(e)
    for _ in range(steps):
        hi = max(range(len(e)), key=e.__getitem__)
        lo = min(range(len(e)), key=e.__getitem__)
        mean = 0.5 * (e[hi] + e[lo])
        e[hi] = mean
        e[lo] = mean
        lowest = min(lowest, worst_edge(e))
    return e, lowest


def evaluate_cycle(seed: int, length: int) -> dict:
    require(length >= 2, "a cycle needs at least two edges")
    h = seed_holonomy(seed)
    floor = abs(h) / length
    e = closing_vector(sub_rng(seed, 100 + length), length, h)
    worst_random = worst_edge(e)
    equal = [h / length] * length
    wolf = [0.0] * (length - 1) + [h]
    final, lowest = equalize_descent(e, 40 * length)
    worst_final = worst_edge(final)
    return {
        "seed": seed,
        "length": length,
        "holonomy": h,
        "floor": floor,
        "closure_error": abs(math.fsum(e) - h),
        "worst_random": worst_random,
        "random_ratio": worst_random / floor,
        "floor_respected": worst_random >= floor - 1e-12 and lowest >= floor - 1e-12,
        "equal_attains": abs(worst_edge(equal) - floor) <= TOL
        and abs(math.fsum(equal) - h) <= TOL,
        "wolf_ratio": worst_edge(wolf) / floor,
        "wolf_ratio_is_length": abs(worst_edge(wolf) / floor - length) <= TOL,
        "descent_ratio": worst_final / floor,
        "descent_reaches_floor": worst_final / floor <= 1.0 + 1e-6,
        "descent_closure_error": abs(math.fsum(final) - h),
    }


# ---------------------------------------------------------------------------------------------
# Parity-constraint systems
# ---------------------------------------------------------------------------------------------

def adjacency(n: int, edges: list[tuple[int, int]]) -> list[list[tuple[int, int]]]:
    adj: list[list[tuple[int, int]]] = [[] for _ in range(n)]
    for idx, (u, v) in enumerate(edges):
        adj[u].append((v, idx))
        adj[v].append((u, idx))
    return adj


def is_connected(n: int, edges: list[tuple[int, int]]) -> bool:
    adj = adjacency(n, edges)
    seen = {0}
    stack = [0]
    while stack:
        u = stack.pop()
        for v, _idx in adj[u]:
            if v not in seen:
                seen.add(v)
                stack.append(v)
    return len(seen) == n


def random_cubic_graph(rng: random.Random, n: int = GRAPH_N) -> list[tuple[int, int]]:
    """A connected simple 3-regular graph by the pairing model with rejection."""
    require(n % 2 == 0 and n >= 4, "a cubic graph needs an even number of vertices, at least 4")
    for _ in range(100000):
        points = [v for v in range(n) for _ in range(GRAPH_DEGREE)]
        rng.shuffle(points)
        edges: set[tuple[int, int]] = set()
        simple = True
        for k in range(0, len(points), 2):
            u, v = points[k], points[k + 1]
            key = (min(u, v), max(u, v))
            if u == v or key in edges:
                simple = False
                break
            edges.add(key)
        if simple:
            edge_list = sorted(edges)
            if is_connected(n, edge_list):
                return edge_list
    raise RuntimeError("VERIFICATION FAILURE: no cubic graph found by rejection sampling")


def arm_defects(arm: str, rng: random.Random, n: int, edges: list[tuple[int, int]]) -> list[int]:
    if arm == "gauge_planted":
        potential = [rng.randrange(2) for _ in range(n)]
        return [potential[u] ^ potential[v] for u, v in edges]
    if arm == "antiferro":
        return [1] * len(edges)
    if arm == "random_sign":
        return [rng.randrange(2) for _ in edges]
    raise RuntimeError(f"VERIFICATION FAILURE: unknown arm {arm!r}")


def unsat_count(edges: list[tuple[int, int]], defects: list[int], x: list[int]) -> int:
    return sum(1 for idx, (u, v) in enumerate(edges) if (x[u] ^ x[v]) != defects[idx])


def frustrated_fundamental_cycles(
    n: int, edges: list[tuple[int, int]], defects: list[int]
) -> tuple[int, list[int]]:
    """Integrate the defects along a breadth-first spanning tree from vertex 0.

    Returns the number of non-tree edges whose fundamental cycle has odd holonomy, and the tree
    potential. The potential leaves exactly that many edges unmet.
    """
    adj = adjacency(n, edges)
    potential = [-1] * n
    potential[0] = 0
    tree: set[int] = set()
    queue = [0]
    head = 0
    while head < len(queue):
        u = queue[head]
        head += 1
        for v, idx in adj[u]:
            if potential[v] < 0:
                potential[v] = potential[u] ^ defects[idx]
                tree.add(idx)
                queue.append(v)
    require(all(p >= 0 for p in potential), "the graph must be connected")
    frustrated = sum(
        1
        for idx, (u, v) in enumerate(edges)
        if idx not in tree and (potential[u] ^ potential[v]) != defects[idx]
    )
    return frustrated, potential


def exact_ground(
    n: int, edges: list[tuple[int, int]], defects: list[int]
) -> tuple[int, list[int]]:
    """Exact minimum number of unmet edges, by Gray-code enumeration with vertex 0 pinned at 0.

    Returns the minimum and every minimizing assignment as a bit mask (bit `v` is `x[v]`).
    Pinning vertex 0 keeps one representative of each pair related by the global flip.
    """
    adj = adjacency(n, edges)
    x = [0] * n
    unsat = unsat_count(edges, defects, x)
    best = unsat
    states = [0]
    mask = 0
    for step in range(1, 1 << (n - 1)):
        v = (step & -step).bit_length()
        for w, idx in adj[v]:
            if (x[v] ^ x[w]) != defects[idx]:
                unsat -= 1
            else:
                unsat += 1
        x[v] ^= 1
        mask ^= 1 << v
        if unsat < best:
            best = unsat
            states = [mask]
        elif unsat == best:
            states.append(mask)
    return best, states


def brute_force_ground(n: int, edges: list[tuple[int, int]], defects: list[int]) -> int:
    """Plain enumeration of every assignment; a cross-check for `exact_ground` on small systems."""
    best = len(edges)
    for mask in range(1 << n):
        x = [(mask >> v) & 1 for v in range(n)]
        best = min(best, unsat_count(edges, defects, x))
    return best


def build_graph_instance(seed: int, arm: str) -> dict:
    """The graph of a seed is shared by the three arms; only the defects differ."""
    edges = random_cubic_graph(sub_rng(seed, 21))
    defects = arm_defects(arm, sub_rng(seed, 30 + GRAPH_ARMS.index(arm)), GRAPH_N, edges)
    return {"n": GRAPH_N, "edges": edges, "defects": defects, "arm": arm, "seed": seed}


def evaluate_graph_instance(seed: int, arm: str) -> dict:
    inst = build_graph_instance(seed, arm)
    frustrated, potential = frustrated_fundamental_cycles(
        inst["n"], inst["edges"], inst["defects"]
    )
    tree_unsat = unsat_count(inst["edges"], inst["defects"], potential)
    min_unsat, states = exact_ground(inst["n"], inst["edges"], inst["defects"])
    return {
        "seed": seed,
        "arm": arm,
        "edges": len(inst["edges"]),
        "frustrated_cycles": frustrated,
        "tree_potential_unsat": tree_unsat,
        "min_unsat": min_unsat,
        "zero_holonomy": frustrated == 0,
        "has_potential": min_unsat == 0,
        "holonomy_potential_agree": (frustrated == 0) == (min_unsat == 0),
        "min_le_frustrated_cycles": min_unsat <= frustrated,
        "tree_unsat_equals_cycles": tree_unsat == frustrated,
        "unsat_fraction": min_unsat / len(inst["edges"]),
        "ground_states": len(states),
    }


# ---------------------------------------------------------------------------------------------
# H-T3-3: mean-field midpoint of two exact ground states
# ---------------------------------------------------------------------------------------------

def spins_of(mask: int, n: int) -> list[float]:
    """Hard spins `+1` (bit 0) and `-1` (bit 1)."""
    return [1.0 - 2.0 * ((mask >> v) & 1) for v in range(n)]


def mean_field_energy(
    edges: list[tuple[int, int]], defects: list[int], m: list[float]
) -> float:
    """Multilinear relaxation of the unmet-edge count.

    An edge demanding disagreement (defect 1) contributes `(1 + m_u m_v) / 2`; an edge demanding
    agreement (defect 0) contributes `(1 - m_u m_v) / 2`. At hard spins this is the unmet count.
    """
    total = 0.0
    for idx, (u, v) in enumerate(edges):
        sign = 1.0 if defects[idx] == 1 else -1.0
        total += (1.0 + sign * m[u] * m[v]) / 2.0
    return total


def gauge_nearest(mask_a: int, mask_b: int, n: int) -> tuple[int, int]:
    """Replace `mask_b` by its global flip when that copy is nearer to `mask_a`.

    Returns the chosen copy and its Hamming distance to `mask_a`.
    """
    full = (1 << n) - 1
    distance = popcount(mask_a ^ mask_b)
    if 2 * distance > n:
        mask_b ^= full
        distance = n - distance
    return mask_b, distance


def interpolation_spike(
    n: int,
    edges: list[tuple[int, int]],
    defects: list[int],
    mask_a: int,
    mask_b: int,
    gauge_reduce: bool = True,
) -> dict:
    """Energy of the midpoint of two assignments above the worse endpoint, and its closed form.

    For two ground states differing on the set `S`, with `e_in` edges inside `S` of which `u_in`
    are unmet, the predicted spike is `(e_in - 2 * u_in) / 2`. With `gauge_reduce` the second
    state is first replaced by its global flip when that copy is nearer; without it the two masks
    are averaged as given (a pinned reference spin).
    """
    if gauge_reduce:
        mask_b, distance = gauge_nearest(mask_a, mask_b, n)
    else:
        distance = popcount(mask_a ^ mask_b)
    a = spins_of(mask_a, n)
    b = spins_of(mask_b, n)
    mid = [0.5 * (p + q) for p, q in zip(a, b)]
    energy_a = mean_field_energy(edges, defects, a)
    energy_b = mean_field_energy(edges, defects, b)
    energy_mid = mean_field_energy(edges, defects, mid)
    diff = mask_a ^ mask_b
    e_in = 0
    u_in = 0
    for idx, (u, v) in enumerate(edges):
        if (diff >> u) & 1 and (diff >> v) & 1:
            e_in += 1
            if (((mask_a >> u) ^ (mask_a >> v)) & 1) != defects[idx]:
                u_in += 1
    predicted = (e_in - 2 * u_in) / 2.0
    spike = energy_mid - max(energy_a, energy_b)
    return {
        "distance": distance,
        "energy_a": energy_a,
        "energy_b": energy_b,
        "energy_mid": energy_mid,
        "spike": spike,
        "predicted": predicted,
        "formula_error": abs(spike - predicted),
        "internal_edges": e_in,
        "internal_unsat": u_in,
    }


def evaluate_interpolation(seed: int) -> dict:
    """Midpoints between exact ground states of the antiferromagnetic instance of a seed."""
    inst = build_graph_instance(seed, "antiferro")
    n, edges, defects = inst["n"], inst["edges"], inst["defects"]
    min_unsat, states = exact_ground(n, edges, defects)
    truncated = len(states) > GROUND_STATE_CAP
    pool = states[:GROUND_STATE_CAP]
    far_pair = None
    far_distance = 0
    for i in range(len(pool)):
        for j in range(i + 1, len(pool)):
            d = popcount(pool[i] ^ pool[j])
            d = min(d, n - d)
            if d > far_distance:
                far_distance = d
                far_pair = (pool[i], pool[j])
    rng = sub_rng(seed, 41)
    sampled: list[tuple[int, int]] = []
    if len(pool) >= 2:
        for _ in range(30):
            i, j = rng.sample(range(len(pool)), 2)
            sampled.append((pool[i], pool[j]))
    evaluated: list[dict] = []
    far = None
    if far_pair is not None and far_distance >= 2:
        far = interpolation_spike(n, edges, defects, far_pair[0], far_pair[1])
        evaluated.append(far)
    evaluated.extend(interpolation_spike(n, edges, defects, a, b) for a, b in sampled)
    independent = [r for r in evaluated if r["internal_edges"] == 0]
    return {
        "seed": seed,
        "min_unsat": min_unsat,
        "ground_states": len(states),
        "ground_states_truncated": truncated,
        "pairs_evaluated": len(evaluated),
        "has_far_pair": far is not None,
        "far_distance": far_distance if far is not None else 0,
        "far_spike": far["spike"] if far is not None else 0.0,
        "far_dead_zone": far is not None and far["spike"] > TOL,
        "independent_flip_pairs": len(independent),
        "independent_max_abs_spike": max((abs(r["spike"]) for r in independent), default=0.0),
        "formula_max_error": max((r["formula_error"] for r in evaluated), default=0.0),
        "min_spike": min((r["spike"] for r in evaluated), default=0.0),
        "any_dead_zone": any(r["spike"] > TOL for r in evaluated),
        "endpoints_at_ground": all(
            abs(r["energy_a"] - min_unsat) <= TOL and abs(r["energy_b"] - min_unsat) <= TOL
            for r in evaluated
        ),
    }


def odd_cycle_instance(seed: int, length: int) -> tuple[list[tuple[int, int]], list[int]]:
    """A cycle of `length` edges with random defects forced to odd holonomy.

    Edge `k` joins vertex `k` and vertex `(k + 1) % length`.
    """
    require(length >= 3, "an odd-holonomy cycle needs at least three edges")
    rng = sub_rng(seed, 200 + length)
    defects = [rng.randrange(2) for _ in range(length)]
    if sum(defects) % 2 == 0:
        defects[rng.randrange(length)] ^= 1
    edges = [(k, (k + 1) % length) for k in range(length)]
    return edges, defects


def cycle_ground_state(length: int, defects: list[int], unmet: int) -> int:
    """The assignment (vertex 0 at 0) that meets every edge of the cycle except edge `unmet`."""
    x = [0] * length
    for step in range(1, length):
        k = (unmet + step) % length
        x[(k + 1) % length] = x[k] ^ defects[k]
    if x[0] == 1:
        x = [b ^ 1 for b in x]
    mask = 0
    for v, b in enumerate(x):
        mask |= b << v
    return mask


def evaluate_cycle_interpolation(seed: int, length: int) -> dict:
    """Midpoints between the ground states of an odd-holonomy cycle.

    The ground states leave exactly one edge unmet. Two of them whose unmet edges are `d` apart
    (the shorter way round) differ, up to the global flip, on a path of `d` vertices, so the
    predicted spike is `(d - 1) / 2`: flat for neighbours, largest for the farthest pair.
    """
    edges, defects = odd_cycle_instance(seed, length)
    states = [cycle_ground_state(length, defects, k) for k in range(length)]
    energies = [
        unsat_count(edges, defects, [(m >> v) & 1 for v in range(length)]) for m in states
    ]
    adjacent = [
        interpolation_spike(length, edges, defects, states[k], states[(k + 1) % length])
        for k in range(length)
    ]
    far = interpolation_spike(length, edges, defects, states[0], states[length // 2])
    rng = sub_rng(seed, 300 + length)
    i, j = rng.sample(range(length), 2)
    extra = interpolation_spike(length, edges, defects, states[i], states[j])
    evaluated = adjacent + [far, extra]
    far_law = (length // 2 - 1) / 2.0
    return {
        "seed": seed,
        "length": length,
        "ground_energy_one": all(e == 1 for e in energies),
        "distinct_ground_states": len(set(states)),
        "adjacent_pairs": len(adjacent),
        "adjacent_all_distance_one": all(r["distance"] == 1 for r in adjacent),
        "adjacent_flat": max(abs(r["spike"]) for r in adjacent) <= TOL,
        "far_distance": far["distance"],
        "far_spike": far["spike"],
        "far_law": far_law,
        "far_law_holds": abs(far["spike"] - far_law) <= TOL,
        "extra_law_holds": abs(extra["spike"] - (extra["distance"] - 1) / 2.0) <= TOL,
        "formula_max_error": max(r["formula_error"] for r in evaluated),
        "min_spike": min(r["spike"] for r in evaluated),
    }


# ---------------------------------------------------------------------------------------------
# H-T3-4 / WALL-T3: greedy descent against cluster moves on a frustrated block ring
# ---------------------------------------------------------------------------------------------

def build_block_ring(rng: random.Random, blocks: int = RING_BLOCKS, size: int = BLOCK_SIZE) -> dict:
    """A ring of fully connected agreement blocks joined by single bonds of odd total defect.

    Inside a block every pair demands agreement. Consecutive blocks are joined by one bond between
    a random spin of each, with a random defect; the defects around the ring are forced to an odd
    sum, so by the odd-cycle obstruction no assignment meets every edge and the minimum is 1.
    """
    require(blocks >= 3 and size >= 2, "a block ring needs at least 3 blocks of at least 2 spins")
    edges: list[tuple[int, int]] = []
    defects: list[int] = []
    for k in range(blocks):
        base = k * size
        for i in range(size):
            for j in range(i + 1, size):
                edges.append((base + i, base + j))
                defects.append(0)
    ring_defects = [rng.randrange(2) for _ in range(blocks)]
    if sum(ring_defects) % 2 == 0:
        ring_defects[rng.randrange(blocks)] ^= 1
    ring_edges: list[int] = []
    for k in range(blocks):
        u = k * size + rng.randrange(size)
        v = ((k + 1) % blocks) * size + rng.randrange(size)
        ring_edges.append(len(edges))
        edges.append((u, v))
        defects.append(ring_defects[k])
    n = blocks * size
    return {
        "n": n,
        "edges": edges,
        "defects": defects,
        "ring_edges": ring_edges,
        "blocks": blocks,
        "size": size,
        "adj": adjacency(n, edges),
    }


def flip_gain(adj: list[list[tuple[int, int]]], defects: list[int], x: list[int], v: int) -> int:
    """How many fewer edges are unmet after flipping spin `v`."""
    gain = 0
    for w, idx in adj[v]:
        gain += 1 if (x[v] ^ x[w]) != defects[idx] else -1
    return gain


def greedy_single_flip(
    adj: list[list[tuple[int, int]]], defects: list[int], x: list[int]
) -> tuple[list[int], int]:
    """Steepest strict descent by single spin flips, to a local minimum."""
    x = list(x)
    moves = 0
    while True:
        best_v = -1
        best_gain = 0
        for v in range(len(x)):
            g = flip_gain(adj, defects, x, v)
            if g > best_gain:
                best_gain = g
                best_v = v
        if best_v < 0:
            return x, moves
        x[best_v] ^= 1
        moves += 1


def cluster_gain(
    edges: list[tuple[int, int]], defects: list[int], x: list[int], cluster: set[int]
) -> int:
    """How many fewer edges are unmet after flipping every spin of `cluster` together."""
    gain = 0
    for idx, (u, v) in enumerate(edges):
        if (u in cluster) != (v in cluster):
            gain += 1 if (x[u] ^ x[v]) != defects[idx] else -1
    return gain


def block_run(system: dict, start: int, run: int) -> set[int]:
    size, blocks = system["size"], system["blocks"]
    cluster: set[int] = set()
    for offset in range(run):
        base = ((start + offset) % blocks) * size
        cluster.update(range(base, base + size))
    return cluster


def cluster_descent(system: dict, x: list[int], max_run: int) -> tuple[list[int], int]:
    """Single-flip descent, then strict descent by flipping runs of up to `max_run` whole blocks."""
    x, _moves = greedy_single_flip(system["adj"], system["defects"], x)
    cluster_moves = 0
    improved = True
    while improved:
        improved = False
        for run in range(1, max_run + 1):
            for start in range(system["blocks"]):
                cluster = block_run(system, start, run)
                if cluster_gain(system["edges"], system["defects"], x, cluster) > 0:
                    for v in cluster:
                        x[v] ^= 1
                    x, _moves = greedy_single_flip(system["adj"], system["defects"], x)
                    cluster_moves += 1
                    improved = True
    return x, cluster_moves


def ring_walls(system: dict, x: list[int]) -> list[int]:
    """Indices `k` of the ring bonds (block `k` to block `k + 1`) that are unmet."""
    walls = []
    for k, idx in enumerate(system["ring_edges"]):
        u, v = system["edges"][idx]
        if (x[u] ^ x[v]) != system["defects"][idx]:
            walls.append(k)
    return walls


def min_wall_gap(walls: list[int], blocks: int) -> int:
    """Smallest circular distance between two unmet ring bonds (`blocks` when there is one)."""
    if len(walls) < 2:
        return blocks
    ordered = sorted(walls)
    gaps = [ordered[i + 1] - ordered[i] for i in range(len(ordered) - 1)]
    gaps.append(ordered[0] + blocks - ordered[-1])
    return min(gaps)


def blocks_in_consensus(system: dict, x: list[int]) -> bool:
    size = system["size"]
    return all(
        len({x[k * size + i] for i in range(size)}) == 1 for k in range(system["blocks"])
    )


def run_ring_arm(system: dict, x0: list[int], arm: str) -> dict:
    if arm == "greedy_single_flip":
        x, _moves = greedy_single_flip(system["adj"], system["defects"], x0)
        cluster_moves = 0
    elif arm == "cluster_full":
        x, cluster_moves = cluster_descent(system, x0, system["blocks"] // 2)
    elif arm == "cluster_bounded_J1":
        x, cluster_moves = cluster_descent(system, x0, 1)
    else:
        raise RuntimeError(f"VERIFICATION FAILURE: unknown arm {arm!r}")
    energy = unsat_count(system["edges"], system["defects"], x)
    walls = ring_walls(system, x)
    return {
        "arm": arm,
        "energy": energy,
        "ground": energy == 1,
        "walls": len(walls),
        "min_wall_gap": min_wall_gap(walls, system["blocks"]),
        "consensus": blocks_in_consensus(system, x),
        "cluster_moves": cluster_moves,
    }


def natural_glass_metrics(seed: int) -> dict:
    """Reported-only: greedy descent on the antiferromagnetic cubic graph, where no blocks exist.

    Compares the local minimum of single-flip descent, and of descent that may also flip both ends
    of an edge together, with the exact minimum. At a single-flip local minimum of a 3-regular
    graph every vertex has at most one unmet edge, so the four outer edges of a pair hold at most
    two unmet ones and no pair move can improve: the pair arm is a declared failure wall.
    """
    inst = build_graph_instance(seed, "antiferro")
    n, edges, defects = inst["n"], inst["edges"], inst["defects"]
    adj = adjacency(n, edges)
    min_unsat, _states = exact_ground(n, edges, defects)
    rng = sub_rng(seed, 61)
    x0 = [rng.randrange(2) for _ in range(n)]
    x, _moves = greedy_single_flip(adj, defects, x0)
    greedy_energy = unsat_count(edges, defects, x)
    improved = True
    while improved:
        improved = False
        for u, v in edges:
            if cluster_gain(edges, defects, x, {u, v}) > 0:
                x[u] ^= 1
                x[v] ^= 1
                x, _moves = greedy_single_flip(adj, defects, x)
                improved = True
    pair_energy = unsat_count(edges, defects, x)
    return {
        "min_unsat": min_unsat,
        "greedy_energy": greedy_energy,
        "greedy_trapped": greedy_energy > min_unsat,
        "pair_energy": pair_energy,
        "pair_trapped": pair_energy > min_unsat,
        "pair_rescued": pair_energy < greedy_energy,
    }


def evaluate_block_ring(seed: int) -> dict:
    system = build_block_ring(sub_rng(seed, 51))
    rng = sub_rng(seed, 52)
    x0 = [rng.randrange(2) for _ in range(system["n"])]
    arms = {arm: run_ring_arm(system, x0, arm) for arm in RING_ARMS}
    return {
        "seed": seed,
        "spins": system["n"],
        "edges": len(system["edges"]),
        "initial_energy": unsat_count(system["edges"], system["defects"], x0),
        "arms": arms,
        "natural": natural_glass_metrics(seed),
    }


# ---------------------------------------------------------------------------------------------
# Statistics
# ---------------------------------------------------------------------------------------------

def mcnemar_exact_p(n10: int, n01: int) -> float:
    """Two-sided exact McNemar p-value from the two discordant counts."""
    n = n10 + n01
    if n == 0:
        return 1.0
    k = min(n10, n01)
    tail = sum(math.comb(n, i) for i in range(k + 1)) / float(2 ** n)
    return min(1.0, 2.0 * tail)


def median(values: list[float]) -> float:
    require(len(values) > 0, "median of an empty list")
    ordered = sorted(values)
    mid = len(ordered) // 2
    if len(ordered) % 2 == 1:
        return ordered[mid]
    return 0.5 * (ordered[mid - 1] + ordered[mid])
