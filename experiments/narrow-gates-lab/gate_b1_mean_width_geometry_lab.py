#!/usr/bin/env python3
"""Gate B1 Lab: Exterior CAR, MeanWidthCapacity, CAT(0), W_1-Agree, and Helstrom DPI.

Runs cleanly under `python3 -B -O` using Python stdlib only.
Does NOT write absolute machine paths to output JSON.
"""

from __future__ import annotations

import itertools
import json
import math
import random
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Sequence, Tuple


def require(cond: bool, msg: str) -> None:
    """Runtime check safe under `python3 -O` (never stripped like `assert`)."""
    if not cond:
        raise RuntimeError(msg)


# ---------------------------------------------------------------------------
# Part 1: Exterior Algebra & Fermionic CAR over Z and F_2
# ---------------------------------------------------------------------------

def _popcount(x: int) -> int:
    return bin(x).count("1")


def build_fermionic_car_operators(q_modes: int) -> Tuple[List[List[List[int]]], List[List[List[int]]]]:
    """Return exact integer matrices L_i (creation) and D_i (annihilation) on 2^Q Fock space."""
    dim = 1 << q_modes
    creates: List[List[List[int]]] = []
    annihs: List[List[List[int]]] = []
    for i in range(q_modes):
        mat_l = [[0] * dim for _ in range(dim)]
        mat_d = [[0] * dim for _ in range(dim)]
        low_mask = (1 << i) - 1
        for s in range(dim):
            sign = -1 if (_popcount(s & low_mask) & 1) else 1
            if not ((s >> i) & 1):
                t = s | (1 << i)
                mat_l[t][s] = sign
            else:
                t = s & ~(1 << i)
                mat_d[t][s] = sign
        creates.append(mat_l)
        annihs.append(mat_d)
    return creates, annihs


def _mat_mul_int(a: List[List[int]], b: List[List[int]]) -> List[List[int]]:
    n = len(a)
    out = [[0] * n for _ in range(n)]
    for i in range(n):
        row_a = a[i]
        row_o = out[i]
        for k in range(n):
            aik = row_a[k]
            if aik == 0:
                continue
            row_b = b[k]
            for j in range(n):
                row_o[j] += aik * row_b[j]
    return out


def _mat_add_int(a: List[List[int]], b: List[List[int]]) -> List[List[int]]:
    n = len(a)
    return [[a[i][j] + b[i][j] for j in range(n)] for i in range(n)]


def _is_zero_mat(a: List[List[int]]) -> bool:
    return all(val == 0 for row in a for val in row)


def _is_identity_mat(a: List[List[int]]) -> bool:
    n = len(a)
    for i in range(n):
        for j in range(n):
            expected = 1 if i == j else 0
            if a[i][j] != expected:
                return False
    return True


def _mat_vec_int(a: List[List[int]], v: List[int]) -> List[int]:
    return [sum(row[j] * v[j] for j in range(len(v))) for row in a]


def _det_exact_int(mat: List[List[int]]) -> int:
    """Exact determinant via Bareiss integer-preserving elimination."""
    n = len(mat)
    if n == 0:
        return 1
    m = [list(row) for row in mat]
    sign = 1
    prev_pivot = 1
    for k in range(n - 1):
        if m[k][k] == 0:
            swap_row = -1
            for r in range(k + 1, n):
                if m[r][k] != 0:
                    swap_row = r
                    break
            if swap_row == -1:
                return 0
            m[k], m[swap_row] = m[swap_row], m[k]
            sign = -sign
        pivot = m[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = m[i][j] * pivot - m[i][k] * m[k][j]
                require(num % prev_pivot == 0, "Bareiss integrality failed")
                m[i][j] = num // prev_pivot
            m[i][k] = 0
        prev_pivot = pivot
    return sign * m[n - 1][n - 1]


def verify_exterior_car_suite() -> Dict[str, object]:
    """Verify exact Z and F_2 CAR identities for Q in {2,3,4} plus Gram determinant identity."""
    per_q: List[Dict[str, object]] = []
    for q in (2, 3, 4):
        creates, annihs = build_fermionic_car_operators(q)
        dim = 1 << q
        ll_pass = 0
        dd_pass = 0
        dl_pass = 0
        f2_pass = 0
        for i in range(q):
            for j in range(q):
                anti_ll = _mat_add_int(_mat_mul_int(creates[i], creates[j]), _mat_mul_int(creates[j], creates[i]))
                anti_dd = _mat_add_int(_mat_mul_int(annihs[i], annihs[j]), _mat_mul_int(annihs[j], annihs[i]))
                anti_dl = _mat_add_int(_mat_mul_int(annihs[j], creates[i]), _mat_mul_int(creates[i], annihs[j]))
                require(_is_zero_mat(anti_ll), f"Q={q}: L_{i}L_{j}+L_{j}L_{i} != 0")
                require(_is_zero_mat(anti_dd), f"Q={q}: D_{i}D_{j}+D_{j}D_{i} != 0")
                ll_pass += 1
                dd_pass += 1
                if i == j:
                    require(_is_identity_mat(anti_dl), f"Q={q}: D_{j}L_{i}+L_{i}D_{j} != I")
                else:
                    require(_is_zero_mat(anti_dl), f"Q={q}: D_{j}L_{i}+L_{i}D_{j} != 0")
                dl_pass += 1
                expected_f2 = 1 if i == j else 0
                f2_ok = all(
                    (anti_dl[r][c] % 2) == (expected_f2 if r == c else 0)
                    for r in range(dim)
                    for c in range(dim)
                )
                require(f2_ok, f"Q={q}: F2 CAR check failed at ({i},{j})")
                f2_pass += 1
        per_q.append({
            "q_modes": q,
            "fock_dim": dim,
            "pairs_checked": q * q,
            "ll_anticomm_zero": ll_pass,
            "dd_anticomm_zero": dd_pass,
            "dl_delta_identity": dl_pass,
            "f2_parity_identity": f2_pass,
        })

    # Gram determinant identity: || (sum v_a L_a) ... |0> ||_2^2 == det(V^T V)
    gram_cases = [
        (3, [[1, 2, -1], [0, 3, 1]]),
        (4, [[2, 1, 0, -1], [1, -1, 3, 0], [0, 2, 1, 2]]),
    ]
    gram_results: List[Dict[str, object]] = []
    for q, vecs in gram_cases:
        creates, _ = build_fermionic_car_operators(q)
        dim = 1 << q
        state = [0] * dim
        state[0] = 1
        for vec in vecs:
            next_state = [0] * dim
            for mode_idx, coeff in enumerate(vec):
                if coeff == 0:
                    continue
                img = _mat_vec_int(creates[mode_idx], state)
                for r in range(dim):
                    next_state[r] += coeff * img[r]
            state = next_state
        norm_sq = sum(x * x for x in state)
        k = len(vecs)
        gram = [[sum(vecs[a][m] * vecs[b][m] for m in range(q)) for b in range(k)] for a in range(k)]
        det_gram = _det_exact_int(gram)
        require(norm_sq == det_gram, f"Exterior norm^2 {norm_sq} != Gram det {det_gram}")
        gram_results.append({
            "q_modes": q,
            "k_form": k,
            "wedge_norm_sq": norm_sq,
            "gram_det": det_gram,
            "exact_match": True,
        })

    return {"per_q": per_q, "gram_wedge_identities": gram_results}


# ---------------------------------------------------------------------------
# Part 2: 2D and 3D MeanWidthCapacity & Intersecting Submodularity
# ---------------------------------------------------------------------------

Point2 = Tuple[float, float]
Point3 = Tuple[float, float, float]


def convex_hull_2d(points: Sequence[Point2]) -> List[Point2]:
    """Andrew's monotone chain 2D convex hull in CCW order without repeated endpoints."""
    pts = sorted(set(points))
    if len(pts) <= 1:
        return list(pts)

    def cross(o: Point2, a: Point2, b: Point2) -> float:
        return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])

    lower: List[Point2] = []
    for p in pts:
        while len(lower) >= 2 and cross(lower[-2], lower[-1], p) <= 1e-12:
            lower.pop()
        lower.append(p)
    upper: List[Point2] = []
    for p in reversed(pts):
        while len(upper) >= 2 and cross(upper[-2], upper[-1], p) <= 1e-12:
            upper.pop()
        upper.append(p)
    return lower[:-1] + upper[:-1]


def mean_width_2d(points: Sequence[Point2]) -> float:
    """Exact 2D convex-hull mean width W(P) = Perimeter(CH(P)) / pi."""
    hull = convex_hull_2d(points)
    m = len(hull)
    if m <= 1:
        return 0.0
    if m == 2:
        dx = hull[1][0] - hull[0][0]
        dy = hull[1][1] - hull[0][1]
        return (2.0 * math.hypot(dx, dy)) / math.pi
    perim = 0.0
    for i in range(m):
        a = hull[i]
        b = hull[(i + 1) % m]
        perim += math.hypot(b[0] - a[0], b[1] - a[1])
    return perim / math.pi


def _numerical_mean_width_2d(points: Sequence[Point2], steps: int = 3600) -> float:
    if len(points) <= 1:
        return 0.0
    total = 0.0
    for k in range(steps):
        ang = math.pi * (k + 0.5) / float(steps)
        ux, uy = math.cos(ang), math.sin(ang)
        vals = [ux * p[0] + uy * p[1] for p in points]
        total += max(vals) - min(vals)
    return total / float(steps)


def _sub3(a: Point3, b: Point3) -> Point3:
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def _dot3(a: Point3, b: Point3) -> float:
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def _cross3(a: Point3, b: Point3) -> Point3:
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def _norm3(a: Point3) -> float:
    return math.sqrt(_dot3(a, a))


def _unit3(a: Point3) -> Point3:
    n = _norm3(a)
    require(n > 1e-12, "Zero vector cannot be normalized")
    return (a[0] / n, a[1] / n, a[2] / n)


def _signed_tet_volume(a: Point3, b: Point3, c: Point3, d: Point3) -> float:
    return _dot3(_sub3(b, a), _cross3(_sub3(c, a), _sub3(d, a))) / 6.0


def exact_mean_width_3d_polytope(points: Sequence[Point3]) -> float:
    """Exact 3D mean width for full-dim polytopes via edge-dihedral formula, with degenerate fallbacks."""
    pts = sorted(set(points))
    n = len(pts)
    if n <= 1:
        return 0.0
    if n == 2:
        return _norm3(_sub3(pts[1], pts[0])) / 2.0

    # Find initial non-collinear triangle
    p0 = pts[0]
    p1 = None
    for idx in range(1, n):
        if _norm3(_sub3(pts[idx], p0)) > 1e-10:
            p1 = pts[idx]
            break
    if p1 is None:
        return 0.0
    p2 = None
    for p in pts:
        if _norm3(_cross3(_sub3(p1, p0), _sub3(p, p0))) > 1e-10:
            p2 = p
            break
    if p2 is None:
        # Collinear segment
        dir_u = _unit3(_sub3(p1, p0))
        projs = [_dot3(_sub3(p, p0), dir_u) for p in pts]
        return (max(projs) - min(projs)) / 2.0

    # Check if coplanar
    n_plane = _unit3(_cross3(_sub3(p1, p0), _sub3(p2, p0)))
    max_h = max(abs(_dot3(_sub3(p, p0), n_plane)) for p in pts)
    if max_h <= 1e-9:
        # Embed coplanar points into 2D frame: W_3D(flat K) = (pi / 4) * W_2D(flat K)
        e1 = _unit3(_sub3(p1, p0))
        e2 = _cross3(n_plane, e1)
        pts2 = [(_dot3(_sub3(p, p0), e1), _dot3(_sub3(p, p0), e2)) for p in pts]
        return (math.pi / 4.0) * mean_width_2d(pts2)

    # Full 3D polytope: gift-wrapped triangular faces grouped by coplanar outward normals
    # First orient every extreme face via all triples (slow only for tiny point sets; here |P| <= 18)
    raw_faces: Dict[Tuple[int, ...], Point3] = {}
    for i, j, k in itertools.combinations(range(n), 3):
        a, b, c = pts[i], pts[j], pts[k]
        cr = _cross3(_sub3(b, a), _sub3(c, a))
        cr_n = _norm3(cr)
        if cr_n <= 1e-11:
            continue
        nu = (cr[0] / cr_n, cr[1] / cr_n, cr[2] / cr_n)
        dots = [_dot3(_sub3(p, a), nu) for p in pts]
        hi = max(dots)
        lo = min(dots)
        if lo < -1e-9 and hi > 1e-9:
            continue
        if lo >= -1e-9:
            nu = (-nu[0], -nu[1], -nu[2])
            dots = [-d for d in dots]
        on_plane = tuple(idx for idx, d in enumerate(dots) if abs(d) <= 1e-9)
        if len(on_plane) < 3 or on_plane in raw_faces:
            continue
        # Double-check all vertices are on or behind plane
        if max(dots) <= 1e-9:
            raw_faces[on_plane] = nu

    # Build polygonal faces with cyclic vertex order and collect edges -> adjacent face normals
    edge_normals: Dict[Tuple[int, int], List[Point3]] = {}
    for f_idxs, nu in raw_faces.items():
        origin = pts[f_idxs[0]]
        ref = _unit3(_sub3(pts[f_idxs[1]], origin))
        ortho = _cross3(nu, ref)
        cx = sum(pts[idx][0] for idx in f_idxs) / float(len(f_idxs))
        cy = sum(pts[idx][1] for idx in f_idxs) / float(len(f_idxs))
        cz = sum(pts[idx][2] for idx in f_idxs) / float(len(f_idxs))
        center = (cx, cy, cz)
        ordered = sorted(
            f_idxs,
            key=lambda idx: math.atan2(
                _dot3(_sub3(pts[idx], center), ortho),
                _dot3(_sub3(pts[idx], center), ref),
            ),
        )
        m = len(ordered)
        for pos in range(m):
            u = ordered[pos]
            v = ordered[(pos + 1) % m]
            ekey = (u, v) if u < v else (v, u)
            edge_normals.setdefault(ekey, []).append(nu)

    # W_3D(K) = (1 / (4*pi)) * sum_e len(e) * arccos(n1 . n2)
    total = 0.0
    for (u, v), normals in edge_normals.items():
        require(len(normals) == 2, f"3D convex hull edge {(u, v)} has {len(normals)} faces")
        cos_ang = max(-1.0, min(1.0, _dot3(normals[0], normals[1])))
        beta = math.acos(cos_ang)
        length = _norm3(_sub3(pts[v], pts[u]))
        total += length * beta
    return total / (4.0 * math.pi)


def _fibonacci_sphere_directions(m: int = 2048) -> List[Point3]:
    dirs: List[Point3] = []
    golden = math.pi * (3.0 - math.sqrt(5.0))
    for i in range(m):
        y = 1.0 - 2.0 * ((i + 0.5) / float(m))
        r = math.sqrt(max(0.0, 1.0 - y * y))
        theta = golden * i
        dirs.append((math.cos(theta) * r, y, math.sin(theta) * r))
    return dirs


_SPHERE_DIRS_2048 = _fibonacci_sphere_directions(2048)


def _numerical_mean_width_3d(points: Sequence[Point3]) -> float:
    if len(points) <= 1:
        return 0.0
    total = 0.0
    for u in _SPHERE_DIRS_2048:
        vals = [u[0] * p[0] + u[1] * p[1] + u[2] * p[2] for p in points]
        total += max(vals) - min(vals)
    return total / float(len(_SPHERE_DIRS_2048))


def verify_mean_width_geometry(seed: int = 20261206) -> Dict[str, object]:
    """Verify exact 2D/3D MeanWidthCapacity formulas, intersecting submodularity, and disjoint break."""
    rng = random.Random(seed)

    # Exact 2D benchmark: unit square [0,1]^2 -> perimeter 4, W = 4/pi
    unit_sq = [(0.0, 0.0), (1.0, 0.0), (1.0, 1.0), (0.0, 1.0)]
    w2_sq_exact = mean_width_2d(unit_sq)
    w2_sq_expected = 4.0 / math.pi
    w2_sq_quad = _numerical_mean_width_2d(unit_sq)
    require(abs(w2_sq_exact - w2_sq_expected) < 1e-12, "2D unit square exact W failed")
    require(abs(w2_sq_exact - w2_sq_quad) < 1e-4, "2D unit square quadrature mismatch")

    # Exact 3D benchmarks: unit cube -> 1.5; regular tetrahedron -> 3*arccos(-1/3)/(2*pi)
    cube = [(float(x), float(y), float(z)) for x in (0, 1) for y in (0, 1) for z in (0, 1)]
    w3_cube = exact_mean_width_3d_polytope(cube)
    w3_cube_quad = _numerical_mean_width_3d(cube)
    require(abs(w3_cube - 1.5) < 1e-12, f"3D unit cube W={w3_cube} != 1.5")
    require(abs(w3_cube - w3_cube_quad) < 5e-3, "3D unit cube quadrature mismatch")

    # Regular tetrahedron of edge length 1: vertices at (0,0,0), (1,0,0), (0.5, sqrt(3)/2, 0), (0.5, sqrt(3)/6, sqrt(2/3))
    tet = [
        (0.0, 0.0, 0.0),
        (1.0, 0.0, 0.0),
        (0.5, math.sqrt(3.0) / 2.0, 0.0),
        (0.5, math.sqrt(3.0) / 6.0, math.sqrt(2.0 / 3.0)),
    ]
    w3_tet = exact_mean_width_3d_polytope(tet)
    w3_tet_expected = (3.0 * math.acos(-1.0 / 3.0)) / (2.0 * math.pi)
    w3_tet_quad = _numerical_mean_width_3d(tet)
    require(abs(w3_tet - w3_tet_expected) < 1e-12, "3D regular tetrahedron exact W failed")
    require(abs(w3_tet - w3_tet_quad) < 5e-3, "3D regular tetrahedron quadrature mismatch")

    # Intersecting submodularity across 150 2D pairs and 150 3D pairs
    trials_2d = 150
    violations_2d = 0
    max_deficit_2d = 0.0
    for _ in range(trials_2d):
        shared = [(round(rng.uniform(-2.0, 2.0), 4), round(rng.uniform(-2.0, 2.0), 4)) for _ in range(rng.randint(1, 3))]
        only_a = [(round(rng.uniform(-3.0, 3.0), 4), round(rng.uniform(-3.0, 3.0), 4)) for _ in range(rng.randint(2, 6))]
        only_b = [(round(rng.uniform(-3.0, 3.0), 4), round(rng.uniform(-3.0, 3.0), 4)) for _ in range(rng.randint(2, 6))]
        a = shared + only_a
        b = shared + only_b
        inter = list(set(a) & set(b))
        union = list(set(a) | set(b))
        lhs = mean_width_2d(union) + mean_width_2d(inter)
        rhs = mean_width_2d(a) + mean_width_2d(b)
        if lhs > rhs + 1e-10:
            violations_2d += 1
        max_deficit_2d = max(max_deficit_2d, lhs - rhs)
    require(violations_2d == 0, f"2D intersecting submodularity violated {violations_2d} times")

    trials_3d = 150
    violations_3d = 0
    max_deficit_3d = 0.0
    for _ in range(trials_3d):
        shared = [
            (round(rng.uniform(-2.0, 2.0), 4), round(rng.uniform(-2.0, 2.0), 4), round(rng.uniform(-2.0, 2.0), 4))
            for _ in range(rng.randint(1, 3))
        ]
        only_a = [
            (round(rng.uniform(-3.0, 3.0), 4), round(rng.uniform(-3.0, 3.0), 4), round(rng.uniform(-3.0, 3.0), 4))
            for _ in range(rng.randint(3, 6))
        ]
        only_b = [
            (round(rng.uniform(-3.0, 3.0), 4), round(rng.uniform(-3.0, 3.0), 4), round(rng.uniform(-3.0, 3.0), 4))
            for _ in range(rng.randint(3, 6))
        ]
        a = shared + only_a
        b = shared + only_b
        inter = list(set(a) & set(b))
        union = list(set(a) | set(b))
        lhs = exact_mean_width_3d_polytope(union) + exact_mean_width_3d_polytope(inter)
        rhs = exact_mean_width_3d_polytope(a) + exact_mean_width_3d_polytope(b)
        if lhs > rhs + 1e-9:
            violations_3d += 1
        max_deficit_3d = max(max_deficit_3d, lhs - rhs)
    require(violations_3d == 0, f"3D intersecting submodularity violated {violations_3d} times")

    # Explicit negative control: disjoint A, B violate W(A u B) + W(empty) <= W(A) + W(B)
    disj_a = [(0.0, 0.0), (0.0, 0.5)]
    disj_b = [(3.0, 0.0), (3.0, 0.5)]
    w_da = mean_width_2d(disj_a)
    w_db = mean_width_2d(disj_b)
    w_du = mean_width_2d(disj_a + disj_b)
    disjoint_excess = w_du - (w_da + w_db)
    require(disjoint_excess > 1.0, "Expected strong disjoint supermodularity counterexample")

    return {
        "unit_square_2d_exact": round(w2_sq_exact, 8),
        "unit_square_2d_expected": round(w2_sq_expected, 8),
        "unit_square_2d_quad": round(w2_sq_quad, 8),
        "unit_cube_3d_exact": round(w3_cube, 8),
        "unit_cube_3d_quad": round(w3_cube_quad, 8),
        "regular_tet_3d_exact": round(w3_tet, 8),
        "regular_tet_3d_expected": round(w3_tet_expected, 8),
        "regular_tet_3d_quad": round(w3_tet_quad, 8),
        "trials_2d_intersecting": trials_2d,
        "violations_2d_intersecting": violations_2d,
        "max_lhs_minus_rhs_2d": round(max_deficit_2d, 10),
        "trials_3d_intersecting": trials_3d,
        "violations_3d_intersecting": violations_3d,
        "max_lhs_minus_rhs_3d": round(max_deficit_3d, 10),
        "disjoint_counterexample_lhs_gt_rhs": {
            "W_union": round(w_du, 6),
            "W_A_plus_W_B": round(w_da + w_db, 6),
            "excess": round(disjoint_excess, 6),
        },
    }


# ---------------------------------------------------------------------------
# Part 3: CAT(0) CN Inequality & W_1-Agree vs TV / baseDist Blindness
# ---------------------------------------------------------------------------

def _hyperbolic_dist(p: Tuple[float, float], q: Tuple[float, float]) -> float:
    """Poincare upper half-plane (y > 0, curvature -1) exact geodesic distance."""
    dx = p[0] - q[0]
    dy = p[1] - q[1]
    arg = 1.0 + (dx * dx + dy * dy) / (2.0 * p[1] * q[1])
    return math.acosh(max(1.0, arg))


def _hyperbolic_midpoint(x: Tuple[float, float], y: Tuple[float, float]) -> Tuple[float, float]:
    """Geodesic midpoint in Poincare upper half-plane via vertical Möbius alignment."""
    if abs(x[0] - y[0]) < 1e-12:
        return (x[0], math.sqrt(x[1] * y[1]))
    # Geodesic circle center c on real axis and radius R
    c = ((x[0] * x[0] + x[1] * x[1]) - (y[0] * y[0] + y[1] * y[1])) / (2.0 * (x[0] - y[0]))
    r = math.hypot(x[0] - c, x[1])
    tx = math.atan2(x[1], x[0] - c)
    ty = math.atan2(y[1], y[0] - c)
    # Signed geodesic parameter u = ln(tan(theta/2))? Actually arclength s = ln((1+cos)/sin) or -ln(tan(theta/2))
    # For upper half plane semicircle, d(t1, t2) = |ln(tan(t2/2) / tan(t1/2))|, so midpoint has tan(tm/2) = sqrt(tan(tx/2)*tan(ty/2))!
    gm = math.sqrt(math.tan(tx / 2.0) * math.tan(ty / 2.0))
    tm = 2.0 * math.atan(gm)
    return (c + r * math.cos(tm), r * math.sin(tm))


def _sphere_dist(u: Point3, v: Point3) -> float:
    return math.acos(max(-1.0, min(1.0, _dot3(u, v))))


def _sphere_midpoint(u: Point3, v: Point3) -> Point3:
    return _unit3((u[0] + v[0], u[1] + v[1], u[2] + v[2]))


def _w1_1d_path(p: Sequence[float], q: Sequence[float]) -> float:
    """Exact 1-Wasserstein distance W_1(p, q) on path metric {0, ..., n-1} via CDF L1."""
    require(len(p) == len(q), "Distributions must match in support length")
    cdf_p = 0.0
    cdf_q = 0.0
    total = 0.0
    for i in range(len(p) - 1):
        cdf_p += p[i]
        cdf_q += q[i]
        total += abs(cdf_p - cdf_q)
    return total


def _tv_dist(p: Sequence[float], q: Sequence[float]) -> float:
    return 0.5 * sum(abs(a - b) for a, b in zip(p, q))


def verify_cat0_and_w1_agree(seed: int = 20261206) -> Dict[str, object]:
    rng = random.Random(seed + 17)

    # 1. Euclidean R^3 CAT(0) CN check
    cn_euclid_trials = 200
    cn_euclid_viol = 0
    for _ in range(cn_euclid_trials):
        x = tuple(rng.uniform(-5.0, 5.0) for _ in range(3))
        y = tuple(rng.uniform(-5.0, 5.0) for _ in range(3))
        z = tuple(rng.uniform(-5.0, 5.0) for _ in range(3))
        m = ((x[0] + y[0]) * 0.5, (x[1] + y[1]) * 0.5, (x[2] + y[2]) * 0.5)
        lhs = _norm3(_sub3(z, m)) ** 2
        rhs = 0.5 * (_norm3(_sub3(z, x)) ** 2) + 0.5 * (_norm3(_sub3(z, y)) ** 2) - 0.25 * (_norm3(_sub3(x, y)) ** 2)
        if lhs > rhs + 1e-9:
            cn_euclid_viol += 1
    require(cn_euclid_viol == 0, "Euclidean CN check failed")

    # 2. Hyperbolic H^2 (kappa = -1 < 0) CAT(0) CN check
    cn_hyp_trials = 200
    cn_hyp_viol = 0
    max_hyp_margin = 0.0
    for _ in range(cn_hyp_trials):
        x = (rng.uniform(-3.0, 3.0), rng.uniform(0.3, 3.0))
        y = (rng.uniform(-3.0, 3.0), rng.uniform(0.3, 3.0))
        z = (rng.uniform(-3.0, 3.0), rng.uniform(0.3, 3.0))
        m = _hyperbolic_midpoint(x, y)
        # Verify midpoint is actually equidistant to 1e-9
        dxm = _hyperbolic_dist(x, m)
        dym = _hyperbolic_dist(y, m)
        dxy = _hyperbolic_dist(x, y)
        require(abs(dxm - dym) < 1e-8 and abs(dxm + dym - dxy) < 1e-8, "Hyperbolic midpoint check failed")
        lhs = _hyperbolic_dist(z, m) ** 2
        rhs = 0.5 * (_hyperbolic_dist(z, x) ** 2) + 0.5 * (_hyperbolic_dist(z, y) ** 2) - 0.25 * (dxy ** 2)
        if lhs > rhs + 1e-8:
            cn_hyp_viol += 1
        max_hyp_margin = max(max_hyp_margin, rhs - lhs)
    require(cn_hyp_viol == 0, "Hyperbolic CAT(0) CN check failed")

    # 3. Positive-curvature sphere S^2 CN failure witness
    sx = _unit3((1.0, 0.0, 0.2))
    sy = _unit3((-1.0, 0.0, 0.2))
    sz = (0.0, 0.0, -1.0)
    sm = _sphere_midpoint(sx, sy)
    s_lhs = _sphere_dist(sz, sm) ** 2
    s_rhs = 0.5 * (_sphere_dist(sz, sx) ** 2) + 0.5 * (_sphere_dist(sz, sy) ** 2) - 0.25 * (_sphere_dist(sx, sy) ** 2)
    sphere_cn_excess = s_lhs - s_rhs
    require(sphere_cn_excess > 1.0, "Expected positive-curvature S^2 CN counterexample")

    # 4. W_1-agree vs TV / BaseDist scalar blindness on path metric {0..5}
    # Pair A: local shift of mass 0.5 by distance 1 (TV = 0.5, W1 = 0.5)
    p0 = [0.5, 0.5, 0.0, 0.0, 0.0, 0.0]
    q_near = [0.0, 1.0, 0.0, 0.0, 0.0, 0.0]
    # Pair B: long-range shift of mass 0.5 across 5 edges (TV = 0.5, W1 = 2.5)
    q_far = [0.0, 0.5, 0.0, 0.0, 0.0, 0.5]
    tv_near = _tv_dist(p0, q_near)
    tv_far = _tv_dist(p0, q_far)
    w1_near = _w1_1d_path(p0, q_near)
    w1_far = _w1_1d_path(p0, q_far)
    require(abs(tv_near - 0.5) < 1e-12 and abs(tv_far - 0.5) < 1e-12, "Expected equal TV=0.5")
    require(abs(w1_near - 0.5) < 1e-12 and abs(w1_far - 2.5) < 1e-12, "Expected 5x W1 separation")

    # Exact SplitDivergence witness on {0,1,2,3}: p=[1,0,0,0], q=[1/2, 1/6, 0, 1/3] -> TV=0.5, W1=7/6
    p_split = [1.0, 0.0, 0.0, 0.0]
    q_split = [0.5, 1.0 / 6.0, 0.0, 1.0 / 3.0]
    tv_split = _tv_dist(p_split, q_split)
    w1_split = _w1_1d_path(p_split, q_split)
    require(abs(tv_split - 0.5) < 1e-12, "Split witness TV should also be 0.5")
    require(abs(w1_split - 7.0 / 6.0) < 1e-9, f"Expected W1=7/6, got {w1_split}")

    return {
        "euclid_cn_trials": cn_euclid_trials,
        "euclid_cn_violations": cn_euclid_viol,
        "hyperbolic_cn_trials": cn_hyp_trials,
        "hyperbolic_cn_violations": cn_hyp_viol,
        "hyperbolic_max_positive_slack": round(max_hyp_margin, 6),
        "sphere_s2_cn_violation_excess": round(sphere_cn_excess, 6),
        "tv_blind_pairs": {
            "tv_near": tv_near,
            "tv_far": tv_far,
            "tv_split": tv_split,
            "w1_near": w1_near,
            "w1_split": round(w1_split, 6),
            "w1_far": w1_far,
            "far_to_near_w1_ratio": round(w1_far / w1_near, 4),
        },
    }


# ---------------------------------------------------------------------------
# Part 4: Quantum Helstrom Trace-Norm DPI Boundary under Amplitude Damping
# ---------------------------------------------------------------------------

def _amplitude_damp_2x2(rho: List[List[float]], gamma: float) -> List[List[float]]:
    """Exact amplitude damping channel E_gamma(rho) on real-entry qubit density matrix."""
    s = math.sqrt(max(0.0, 1.0 - gamma))
    return [
        [rho[0][0] + gamma * rho[1][1], s * rho[0][1]],
        [s * rho[1][0], (1.0 - gamma) * rho[1][1]],
    ]


def _trace_norm_hermitian_2x2(delta: List[List[float]]) -> float:
    """Exact trace norm ||Delta||_1 = |lambda_+| + |lambda_-| of 2x2 real symmetric matrix."""
    a, b, d = delta[0][0], delta[0][1], delta[1][1]
    tr = a + d
    disc = math.sqrt(max(0.0, (a - d) * (a - d) + 4.0 * b * b))
    l1 = 0.5 * (tr + disc)
    l2 = 0.5 * (tr - disc)
    return abs(l1) + abs(l2)


def verify_helstrom_trace_norm_dpi() -> Dict[str, object]:
    rho0 = [[1.0, 0.0], [0.0, 0.0]]  # |0><0|
    rho1 = [[0.5, 0.5], [0.5, 0.5]]  # |+><+|
    gammas = [0.0, 0.25, 0.5, 0.75, 0.9, 1.0]
    rows: List[Dict[str, float]] = []
    prev_norm = float("inf")
    for g in gammas:
        e0 = _amplitude_damp_2x2(rho0, g)
        e1 = _amplitude_damp_2x2(rho1, g)
        # Check trace preservation
        require(abs((e0[0][0] + e0[1][1]) - 1.0) < 1e-12, "Trace not preserved for e0")
        require(abs((e1[0][0] + e1[1][1]) - 1.0) < 1e-12, "Trace not preserved for e1")
        diff = [[e0[r][c] - e1[r][c] for c in range(2)] for r in range(2)]
        tr_norm = _trace_norm_hermitian_2x2(diff)
        p_helstrom = 0.5 + 0.25 * tr_norm
        require(tr_norm <= prev_norm + 1e-12, f"Trace-norm DPI violated at gamma={g}")
        prev_norm = tr_norm
        rows.append({
            "gamma": g,
            "trace_norm": round(tr_norm, 8),
            "helstrom_bayes_win": round(p_helstrom, 8),
        })
    require(abs(rows[0]["helstrom_bayes_win"] - (0.5 + math.sqrt(2.0) / 4.0)) < 1e-7, "Baseline Helstrom mismatch")
    require(abs(rows[-1]["helstrom_bayes_win"] - 0.5) < 1e-12, "Full damping should collapse Helstrom to 0.5")
    return {"amplitude_damping_dpi": rows, "monotone_dpi_ok": True}


def run_gate_b1() -> Dict[str, object]:
    report = {
        "gate": "B1",
        "car_exterior": verify_exterior_car_suite(),
        "mean_width_geometry": verify_mean_width_geometry(),
        "cat0_and_w1_agree": verify_cat0_and_w1_agree(),
        "helstrom_dpi_boundary": verify_helstrom_trace_norm_dpi(),
    }
    out_dir = Path(__file__).resolve().parent / "results"
    out_dir.mkdir(parents=True, exist_ok=True)
    out_path = out_dir / "gate_b1_mean_width.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    return report


if __name__ == "__main__":
    summary = run_gate_b1()
    print(json.dumps({
        "gate": summary["gate"],
        "car_q_count": len(summary["car_exterior"]["per_q"]),
        "mw_2d_viol": summary["mean_width_geometry"]["violations_2d_intersecting"],
        "mw_3d_viol": summary["mean_width_geometry"]["violations_3d_intersecting"],
        "hyp_cn_viol": summary["cat0_and_w1_agree"]["hyperbolic_cn_violations"],
        "helstrom_gamma0": summary["helstrom_dpi_boundary"]["amplitude_damping_dpi"][0]["helstrom_bayes_win"],
        "helstrom_gamma1": summary["helstrom_dpi_boundary"]["amplitude_damping_dpi"][-1]["helstrom_bayes_win"],
    }, indent=2))
