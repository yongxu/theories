#!/usr/bin/env python3
"""OGP1 overlap-gap-gluing lab (row OGP1, 6 December 2026).

Pure standard library, `-B -O` safe: no check here relies on `assert`; every
verification raises `RuntimeError` on failure.

Three layers, one finite exhibit each (the Lean modules under
`experiments/integrated-correction/general-framework/generative-basis/lean/overlap-gap-gluing/`
carry the proofs; this lab only computes finite instances of them):

1. Static gluing. An odd parity cycle has no global section: a global assignment
   satisfies at most (m-1)/m of its m constraints (2/3 for the 3-cycle), while
   context-indexed local sections satisfy every context (1.0). An even cycle with
   even total parity glues (1.0).
2. Light-cone geometry. Abstract fan-in K=2 cone volume 2^d (a logarithmic depth
   requirement), against the 2D nearest-neighbour Manhattan ball, whose size is
   exactly 2T^2+2T+1 <= (2T+1)^2, so merging two sites needs 2T >= dist_1(u, v):
   a linear horizon.
3. Overlap gap and the XOR-SAT jump. The `twoIslandXorSat` path of 2n+1
   instances keeps the chain x_i xor x_{i+1} = 0 and changes one unary anchor
   per step: all-0 is forced, then the islands {all-0, all-1}, then all-1 is
   forced. Every configuration with Hamming weight strictly in (0, n) violates
   the chain (the forbidden overlap band). Any delta-stable evolution with
   delta < n, and any light-cone-local readout with cone size B < n, fails
   somewhere on the path; GF(2) Gaussian elimination solves every instance and
   takes one discontinuous Hamming jump of size n. A trap for stable dynamics
   on an instance family solved in polynomial time: OGP does not entail P != NP.

Run:  python3 -B -O run_ogp_lab.py      (prints JSON, exits 0)
"""
from __future__ import annotations

import itertools
import json
import math
import sys

sys.dont_write_bytecode = True

ROW = "OGP1"
N_VALUES = (8, 12, 16)
L_VALUES = (4, 8, 16, 32, 64)
T_MAX = 12


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


# ---------------------------------------------------------------------------
# Layer 1: parity contradiction vs gluing
# ---------------------------------------------------------------------------

def parity_cycle(m: int, total_parity: int) -> list[tuple[int, int, int]]:
    """Cycle on m variables: constraints x_i xor x_{i+1 mod m} = b_i.

    The b_i are all 0 except that b_0 = total_parity, so the sum of the right
    hand sides is `total_parity` mod 2.  The cycle is satisfiable iff that sum
    is 0 (summing all constraints cancels every variable twice).
    """
    _require(m >= 2, "cycle needs m >= 2")
    return [(i, (i + 1) % m, (total_parity if i == 0 else 0)) for i in range(m)]


def best_global_fraction(m: int, cons: list[tuple[int, int, int]]) -> float:
    best = 0
    for bits in itertools.product((0, 1), repeat=m):
        sat = sum(1 for a, b, r in cons if bits[a] ^ bits[b] == r)
        best = max(best, sat)
    return best / len(cons)


def context_indexed_fraction(cons: list[tuple[int, int, int]]) -> float:
    """Each context (constraint) gets its own local section: always satisfiable."""
    ok = 0
    for _a, _b, r in cons:
        local = next((x, y) for x in (0, 1) for y in (0, 1) if x ^ y == r)
        if local[0] ^ local[1] == r:
            ok += 1
    return ok / len(cons)


def layer1() -> dict:
    rows = []
    for m in (3, 4, 5, 6, 7):
        for parity in (1, 0):
            cons = parity_cycle(m, parity)
            g = best_global_fraction(m, cons)
            c = context_indexed_fraction(cons)
            rows.append({
                "cycle_length": m,
                "total_parity": parity,
                "glues": g == 1.0,
                "best_global_fraction": round(g, 12),
                "predicted_ceiling": round((m - 1) / m if parity == 1 else 1.0, 12),
                "context_indexed_fraction": c,
            })
    odd3 = next(r for r in rows if r["cycle_length"] == 3 and r["total_parity"] == 1)
    return {
        "cycles": rows,
        "odd_3_cycle_global_ceiling": odd3["best_global_fraction"],
        "odd_3_cycle_context_indexed": odd3["context_indexed_fraction"],
    }


# ---------------------------------------------------------------------------
# Layer 2: abstract K^d vs physical 2D Manhattan light cone
# ---------------------------------------------------------------------------

def manhattan_ball_size(t: int) -> int:
    return sum(1 for dr in range(-t, t + 1) for dc in range(-t, t + 1)
               if abs(dr) + abs(dc) <= t)


def min_abstract_depth(volume_needed: int, k: int = 2) -> int:
    d = 0
    while k ** d < volume_needed:
        d += 1
    return d


def min_physical_merge_time(L: int) -> int:
    """Least T such that some grid site w has both corners in its T-ball."""
    u, v = (0, 0), (L - 1, L - 1)
    t = 0
    while True:
        for r in range(L):
            for c in range(L):
                du = abs(r - u[0]) + abs(c - u[1])
                dv = abs(r - v[0]) + abs(c - v[1])
                if du <= t and dv <= t:
                    return t
        t += 1


def layer2() -> dict:
    balls = []
    for t in range(T_MAX + 1):
        size = manhattan_ball_size(t)
        balls.append({
            "T": t,
            "ball_size": size,
            "exact_formula_2T2_2T_1": 2 * t * t + 2 * t + 1,
            "box_bound_2T1_sq": (2 * t + 1) ** 2,
        })
    horizons = []
    for L in L_VALUES:
        dist = 2 * (L - 1)
        t_phys = min_physical_merge_time(L)
        horizons.append({
            "L": L,
            "corner_dist1": dist,
            "physical_2d_min_T": t_phys,
            "physical_2T_ge_dist1": 2 * t_phys >= dist,
            "abstract_K2_depth_for_segment_volume_L_over_2_plus_1": min_abstract_depth(L // 2 + 1),
            "abstract_K2_depth_for_all_L2_inputs": min_abstract_depth(L * L),
            "abstract_K2_depth_to_merge_two_free_endpoints": 1,
        })
    return {
        "manhattan_balls": balls,
        "horizons": horizons,
        "reading": ("2^d bounds cone volume only (logarithmic depth); 2D nearest-neighbour "
                    "geometry bounds cone radius (linear time 2T >= dist_1). Free wiring "
                    "merges two named endpoints at depth 1: the log bound is about volume."),
    }


# ---------------------------------------------------------------------------
# Layer 3: twoIslandXorSat, stable solvers, GF(2) jump
# ---------------------------------------------------------------------------

def chain_equations(n: int) -> list[tuple[int, int]]:
    """Rows (mask, rhs) over GF(2) for x_i xor x_{i+1} = 0."""
    return [((1 << i) | (1 << (i + 1)), 0) for i in range(n - 1)]


def anchors_at_step(n: int, t: int) -> dict[int, int]:
    """Unary anchors {site: value} of instance I_t, t in 0..2n.

    t <= n: x_j = 0 for j >= t   (one anchor removed per step)
    t >  n: x_j = 1 for j < t-n  (one anchor added per step)
    """
    _require(0 <= t <= 2 * n, "step out of range")
    if t <= n:
        return {j: 0 for j in range(t, n)}
    return {j: 1 for j in range(t - n)}


def instance(n: int, t: int) -> list[tuple[int, int]]:
    rows = chain_equations(n)
    rows += [(1 << j, v) for j, v in sorted(anchors_at_step(n, t).items())]
    return rows


def violations(rows: list[tuple[int, int]], x: int) -> int:
    return sum(1 for mask, rhs in rows if bin(mask & x).count("1") % 2 != rhs)


def path_length(n: int) -> int:
    return 2 * n  # T; instances I_0 .. I_T


def solution_set_small(n: int, rows: list[tuple[int, int]]) -> list[int]:
    return [x for x in range(1 << n) if violations(rows, x) == 0]


def forbidden_band_holds(n: int) -> bool:
    """Every x with 0 < weight(x) < n violates the chain (brute force)."""
    chain = chain_equations(n)
    full = (1 << n) - 1
    for x in range(1, full):
        if violations(chain, x) == 0:
            return False
    return True


def gf2_solve(n: int, rows: list[tuple[int, int]]) -> int | None:
    """Gaussian elimination over GF(2); free variables set to 0."""
    pivots: list[tuple[int, int, int]] = []  # (pivot_bit, mask, rhs)
    for mask, rhs in rows:
        for pb, pm, pr in pivots:
            if mask >> pb & 1:
                mask ^= pm
                rhs ^= pr
        if mask == 0:
            if rhs:
                return None
            continue
        pb = mask.bit_length() - 1
        new = []
        for qb, qm, qr in pivots:
            if qm >> pb & 1:
                qm ^= mask
                qr ^= rhs
            new.append((qb, qm, qr))
        pivots = new + [(pb, mask, rhs)]
    x = 0
    for pb, pm, pr in pivots:
        # fully reduced: pm has pivot pb plus free bits only (free = 0)
        if pr:
            x |= 1 << pb
    return x


def gf2_rank(n: int, rows: list[tuple[int, int]]) -> int:
    basis: list[int] = []
    for mask, _ in rows:
        for b in basis:
            mask = min(mask, mask ^ b)
        if mask:
            basis.append(mask)
            basis.sort(reverse=True)
    return len(basis)


def weight(x: int) -> int:
    return bin(x).count("1")


def stable_walk(n: int, delta: int) -> dict:
    """delta-stable damped coordinate update starting at all-0.

    At each instance: up to `delta` single-bit flips, taken only while the
    current x is invalid.  Each flip is the one with fewest resulting
    violations among flips that do not increase the count (sideways moves
    allowed; ties to the highest index; a bit flipped once in a step is not
    flipped back in the same step).
    """
    x = 0
    traj, valid = [], []
    for t in range(path_length(n) + 1):
        rows = instance(n, t)
        used: set[int] = set()
        for _ in range(delta):
            v = violations(rows, x)
            if v == 0:
                break
            best = None
            for i in range(n):
                if i in used:
                    continue
                vi = violations(rows, x ^ (1 << i))
                if vi <= v and (best is None or (vi, -i) < best):
                    best = (vi, -i)
            if best is None:
                break
            used.add(-best[1])
            x ^= 1 << -best[1]
        traj.append(x)
        valid.append(violations(rows, x) == 0)
    jumps = [weight(a ^ b) for a, b in zip(traj, traj[1:])]
    band = [t for t, xx in enumerate(traj) if 0 < weight(xx) < n]
    first_fail = next((t for t, ok in enumerate(valid) if not ok), None)
    return {
        "delta": delta,
        "pass_rate": round(sum(valid) / len(valid), 12),
        "max_hamming_step": max(jumps),
        "steps_in_forbidden_band": len(band),
        "first_invalid_step": first_fail,
        "first_invalid_weight": None if first_fail is None else weight(traj[first_fail]),
        "first_invalid_in_band": (first_fail is not None and 0 < weight(traj[first_fail]) < n),
        "end_weight": weight(traj[-1]),
    }


def local_readout(n: int, radius: int) -> dict:
    """Light-cone-local expectation readout with rounding.

    A classical stand-in for a p-layer local circuit's <Z_i>: only light-cone
    locality is modelled.  <Z_i> = clamp(zeros - ones, -1, 1) over anchors j
    with |i - j| <= radius; x_i = 1 iff <Z_i> < 0.  One anchor change moves at
    most B = min(n, 2*radius+1) sites, each by at most 2, so the l1 change of
    the expectation vector is at most 2B and the Hamming change at most B.
    """
    B = min(n, 2 * radius + 1)
    prev_z = None
    l1_steps, ham_steps, valid, traj = [], [], [], []
    for t in range(path_length(n) + 1):
        anc = anchors_at_step(n, t)
        z = []
        for i in range(n):
            zeros = sum(1 for j, v in anc.items() if abs(i - j) <= radius and v == 0)
            ones = sum(1 for j, v in anc.items() if abs(i - j) <= radius and v == 1)
            z.append(max(-1, min(1, zeros - ones)))
        x = sum(1 << i for i in range(n) if z[i] < 0)
        if prev_z is not None:
            l1_steps.append(sum(abs(a - b) for a, b in zip(z, prev_z)))
            ham_steps.append(weight(x ^ traj[-1]))
        prev_z = z
        traj.append(x)
        valid.append(violations(instance(n, t), x) == 0)
    return {
        "radius": radius,
        "B": B,
        "max_l1_step": max(l1_steps),
        "l1_bound_2B": 2 * B,
        "l1_bound_holds": max(l1_steps) <= 2 * B,
        "max_hamming_step": max(ham_steps),
        "pass_rate": round(sum(valid) / len(valid), 12),
        "steps_in_forbidden_band": sum(1 for xx in traj if 0 < weight(xx) < n),
    }


def gaussian_path(n: int) -> dict:
    traj, valid = [], []
    for t in range(path_length(n) + 1):
        rows = instance(n, t)
        x = gf2_solve(n, rows)
        _require(x is not None, f"I_{t} must be satisfiable")
        traj.append(x)
        valid.append(violations(rows, x) == 0)
    jumps = [weight(a ^ b) for a, b in zip(traj, traj[1:])]
    nonzero = [(t, j) for t, j in enumerate(jumps) if j]
    return {
        "pass_rate": round(sum(valid) / len(valid), 12),
        "nonzero_jumps": [{"from_step": t, "to_step": t + 1, "hamming": j} for t, j in nonzero],
        "max_hamming_step": max(jumps),
        "steps_in_forbidden_band": sum(1 for xx in traj if 0 < weight(xx) < n),
    }


def instance_profile(n: int) -> dict:
    """Solution counts per step via GF(2) rank, brute-force checked when n <= 12."""
    counts = []
    for t in range(path_length(n) + 1):
        rows = instance(n, t)
        cnt = 2 ** (n - gf2_rank(n, rows))
        if n <= 12:
            sols = solution_set_small(n, rows)
            _require(len(sols) == cnt, f"rank count mismatch at n={n} t={t}")
            _require(set(sols) <= {0, (1 << n) - 1}, f"solution off the islands n={n} t={t}")
        counts.append(cnt)
    full = (1 << n) - 1
    _require(violations(instance(n, 0), 0) == 0, "all-0 must solve I_0")
    _require(violations(instance(n, 2 * n), full) == 0, "all-1 must solve I_T")
    changed = [len(set(instance(n, t)) ^ set(instance(n, t + 1))) for t in range(2 * n)]
    return {
        "T": path_length(n),
        "solution_counts": counts,
        "islands_step": n,
        "constraints_changed_per_step": sorted(set(changed)),
        "forbidden_band_0_n_exclusive": forbidden_band_holds(n),
    }


def layer3() -> dict:
    out = {}
    for n in N_VALUES:
        stable = [stable_walk(n, d) for d in (1, 2, n // 2, n - 1)]
        readouts = [local_readout(n, r) for r in range(0, n)]
        out[str(n)] = {
            "instances": instance_profile(n),
            "stable_local_delta1": stable[0],
            "stable_walks": stable,
            "local_readouts": readouts,
            "gaussian_gf2": gaussian_path(n),
        }
    return out


# ---------------------------------------------------------------------------
# Summary and validation
# ---------------------------------------------------------------------------

HONESTY = {
    "finite_prefix_wall": "ogp_finite_prefix_wall",
    "evaluative_non_entailment": "ogp_evaluative_non_entails",
    "ogp_not_entails_p_ne_np": "ogp_obstruction_cannot_entail_p_ne_np",
    "lab_scope": ("finite instances n in {8, 12, 16}; the local readout is a classical "
                  "stand-in modelling only light-cone locality, not a quantum simulation"),
}


def compute_summary() -> dict:
    return {
        "row": ROW,
        "layer1_gluing": layer1(),
        "layer2_light_cone": layer2(),
        "layer3_overlap_gap": layer3(),
        "honesty_boundaries": HONESTY,
    }


def validate_summary(s: dict) -> None:
    """Raise RuntimeError unless every claimed property holds in `s`."""
    try:
        l1 = s["layer1_gluing"]
        l2 = s["layer2_light_cone"]
        l3 = s["layer3_overlap_gap"]
    except (KeyError, TypeError) as exc:
        raise RuntimeError(f"missing layer: {exc}") from exc
    _require(abs(l1["odd_3_cycle_global_ceiling"] - 2 / 3) < 1e-9, "odd 3-cycle ceiling != 2/3")
    _require(l1["odd_3_cycle_context_indexed"] == 1.0, "context-indexed must be 1.0")
    _require(len(l1["cycles"]) > 0, "no cycles")
    for c in l1["cycles"]:
        _require(abs(c["best_global_fraction"] - c["predicted_ceiling"]) < 1e-9, f"cycle ceiling {c}")
        _require(c["glues"] == (c["total_parity"] == 0), f"gluing iff even parity {c}")
        _require(c["context_indexed_fraction"] == 1.0, f"context-indexed {c}")
    _require(len(l2["manhattan_balls"]) > 0, "no balls")
    for b in l2["manhattan_balls"]:
        _require(b["ball_size"] == b["exact_formula_2T2_2T_1"], f"ball count {b}")
        _require(b["ball_size"] <= b["box_bound_2T1_sq"], f"box bound {b}")
    _require(len(l2["horizons"]) > 0, "no horizons")
    for h in l2["horizons"]:
        _require(h["physical_2T_ge_dist1"], f"2T >= dist {h}")
        _require(h["physical_2d_min_T"] == h["L"] - 1, f"linear horizon {h}")
        _require(h["abstract_K2_depth_for_all_L2_inputs"] == math.ceil(math.log2(h["L"] ** 2)),
                 f"log depth {h}")
    _require(set(l3) == {str(n) for n in N_VALUES}, "layer3 n set")
    for key, rec in l3.items():
        n = int(key)
        inst = rec["instances"]
        _require(inst["forbidden_band_0_n_exclusive"] is True, f"band n={n}")
        _require(inst["constraints_changed_per_step"] == [1], f"one change per step n={n}")
        _require(max(inst["solution_counts"]) == 2 and min(inst["solution_counts"]) == 1,
                 f"islands n={n}")
        _require(len(rec["stable_walks"]) > 0, f"no stable walks n={n}")
        for w in rec["stable_walks"]:
            _require(w["max_hamming_step"] <= w["delta"] < n, f"stability n={n} {w}")
            _require(w["pass_rate"] < 1.0, f"stable walk must fail n={n} {w}")
            _require(w["first_invalid_in_band"] or w["end_weight"] == 0,
                     f"failure must be a gap hit or a stuck end n={n} {w}")
        _require(rec["stable_local_delta1"]["delta"] == 1, "delta1 record")
        _require(len(rec["local_readouts"]) > 0, f"no readouts n={n}")
        for r in rec["local_readouts"]:
            _require(r["l1_bound_holds"] and r["max_l1_step"] <= r["l1_bound_2B"], f"l1 n={n} {r}")
            _require(r["max_hamming_step"] <= r["B"], f"hamming<=B n={n} {r}")
            if r["B"] < n:
                _require(r["pass_rate"] < 1.0 and r["steps_in_forbidden_band"] > 0,
                         f"B<n must fail in band n={n} {r}")
            if r["radius"] >= n - 1:
                _require(r["pass_rate"] == 1.0 and r["max_hamming_step"] == n,
                         f"global cone must solve by one n-jump n={n} {r}")
        g = rec["gaussian_gf2"]
        _require(g["pass_rate"] == 1.0, f"gaussian must solve all n={n}")
        _require(len(g["nonzero_jumps"]) == 1 and g["nonzero_jumps"][0]["hamming"] == n,
                 f"single jump of size n n={n} {g}")
        _require(g["steps_in_forbidden_band"] == 0, f"gaussian never in band n={n}")
    hb = s.get("honesty_boundaries", {})
    for k in ("finite_prefix_wall", "evaluative_non_entailment", "ogp_not_entails_p_ne_np"):
        _require(bool(hb.get(k)), f"honesty boundary {k} missing")


def main() -> int:
    summary = compute_summary()
    validate_summary(summary)
    compact = {
        "row": ROW,
        "validated": True,
        "layer1": {
            "odd_3_cycle_global_ceiling": summary["layer1_gluing"]["odd_3_cycle_global_ceiling"],
            "odd_3_cycle_context_indexed": summary["layer1_gluing"]["odd_3_cycle_context_indexed"],
            "even_cycles_glue": all(c["glues"] for c in summary["layer1_gluing"]["cycles"]
                                    if c["total_parity"] == 0),
        },
        "layer2": summary["layer2_light_cone"],
        "layer3": {
            n: {
                "T": rec["instances"]["T"],
                "stable_local_delta1": rec["stable_local_delta1"],
                "local_readouts_B_lt_n_all_fail": all(
                    r["pass_rate"] < 1.0 for r in rec["local_readouts"] if r["B"] < n_int),
                "local_readout_max_l1_over_2B": max(
                    r["max_l1_step"] / r["l1_bound_2B"] for r in rec["local_readouts"]),
                "gaussian_gf2": rec["gaussian_gf2"],
            }
            for n, rec in summary["layer3_overlap_gap"].items()
            for n_int in (int(n),)
        },
        "honesty_boundaries": summary["honesty_boundaries"],
    }
    json.dump(compact, sys.stdout, indent=2, sort_keys=True)
    sys.stdout.write("\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
