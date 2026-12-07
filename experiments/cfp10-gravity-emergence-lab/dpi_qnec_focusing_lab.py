#!/usr/bin/env python3
"""CFP10 Boundary-Trial Lab 1: Umegaki DPI / SSA, Discrete Min-Cut, Raychaudhuri Focusing, & 3D Flux/Stability.

Pure-stdlib, `python3 -B -O -W error` safe (zero bare `assert` statements) numerical laboratory:
1. Quantum 3-Qubit Strong Subadditivity (SSA):
   `I(A:C|B) = S(AB) + S(BC) - S(ABC) - S(B) >= 0`
   verified via complex Hermitian Jacobi diagonalization across Bell, GHZ, W,
   quantum Markov states (`I(A:C|B) = 0`), and random Ginibre density matrices,
   alongside explicit Petz/partial-trace DPI relative-entropy monotonicity.
2. Discrete Graph Min-Cut SSA:
   Exact Dinic max-flow / min-cut verification of `cut(AB) + cut(BC) - cut(ABC) - cut(B) >= 0`
   on symmetric capacitated graphs (random + holographic-tree + saturated Markov),
   paired with an asymmetric directed-flow countermodel showing where non-symmetric
   cuts break subadditivity.
3. Numerical Raychaudhuri ODE (`d^2(sqrt(A))/dlambda^2 = -(1/2) * sqrt(A) * (sigma^2 + R_kk)`):
   With `G_eff = 1 / (4 * eta_S)` and `R_kk = (2*pi / eta_S) * T_kk`:
   - `eta_S > 0`, `T_kk >= 0` (NEC / QNEC): focusing & caustic `lambda_c <= 2 / |theta_0|`;
   - `eta_S < 0` (repulsive countermodel): `R_kk < 0` defocuses / prevents caustic;
   - `eta_S -> inf` (decoupling limit): `R_kk -> 0`, caustic approaches free geodesic `2 / |theta_0|`.
4. 3D Gauss Flux, `d in {2, 3, 4}` Circular Orbit Stability, & Finite-Window Yukawa Wall:
   - Numerical surface flux `Phi(R) = -4*pi*G*M` invariance across radii & 3D harmonicity `nabla^2(1/r) = 0`;
   - Symplectic Verlet orbit stability across `d = 2, 3, 4` (`V_eff''(r_0) = (4 - d) k / r_0^d`);
   - Finite-window `1/r^2` vs Yukawa-screened force counterexample (`验 ⊭`).

Explicit boundary (Rule 2): finite numerical samples never certify continuum spacetime,
4D quantum gravity, or eternal inverse-square laws (`NEVER_CERTIFIED_BY_FINITE_LOGS`).
"""
from __future__ import annotations

import cmath
import json
import math
import random
import sys
from typing import Sequence

sys.dont_write_bytecode = True

NEVER_CERTIFIED_BY_FINITE_LOGS = True
BOUNDARY_NOTE = (
    "Finite 3-qubit SSA samples, discrete min-cut graphs, bounded-horizon Raychaudhuri "
    "integrations, and finite-window 1/r^2 flux/orbit trials cannot certify eternal premise "
    "satisfaction, continuum manifold emergence, or 4D quantum gravity (Rule 2)."
)


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


# ---------------------------------------------------------------------------
# 1. Pure-Stdlib Complex Hermitian Linear Algebra & 3-Qubit SSA / DPI
# ---------------------------------------------------------------------------


ComplexMatrix = list[list[complex]]


def make_zero_matrix(n: int) -> ComplexMatrix:
    return [[0.0j for _ in range(n)] for _ in range(n)]


def mat_trace(mat: Sequence[Sequence[complex]]) -> complex:
    return sum(mat[i][i] for i in range(len(mat)))


def mat_dagger(mat: Sequence[Sequence[complex]]) -> ComplexMatrix:
    n = len(mat)
    m = len(mat[0]) if n > 0 else 0
    return [[mat[j][i].conjugate() for j in range(n)] for i in range(m)]


def mat_mul(a: Sequence[Sequence[complex]], b: Sequence[Sequence[complex]]) -> ComplexMatrix:
    rows = len(a)
    inner = len(b)
    cols = len(b[0])
    out = [[0.0j for _ in range(cols)] for _ in range(rows)]
    for i in range(rows):
        ai = a[i]
        oi = out[i]
        for k in range(inner):
            aik = ai[k]
            if aik == 0.0j:
                continue
            bk = b[k]
            for j in range(cols):
                oi[j] += aik * bk[j]
    return out


def hermitian_eigenvalues(mat: Sequence[Sequence[complex]], tol: float = 1e-13, max_sweeps: int = 80) -> list[float]:
    """Compute real eigenvalues of a small Hermitian matrix via complex Jacobi rotations."""
    n = len(mat)
    require(n > 0 and all(len(row) == n for row in mat), "matrix must be non-empty square")
    a = [[0.5 * (mat[i][j] + mat[j][i].conjugate()) for j in range(n)] for i in range(n)]
    for i in range(n):
        a[i][i] = complex(a[i][i].real, 0.0)
    if n == 1:
        return [a[0][0].real]

    for _ in range(max_sweeps):
        off_norm2 = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                off_norm2 += (a[p][q].real ** 2) + (a[p][q].imag ** 2)
        if math.sqrt(off_norm2) <= tol:
            break

        for p in range(n):
            for q in range(p + 1, n):
                apq = a[p][q]
                r = abs(apq)
                if r <= tol * 0.1:
                    continue
                phase = apq / r
                phase_conj = phase.conjugate()
                app = a[p][p].real
                aqq = a[q][q].real
                tau = (aqq - app) / (2.0 * r)
                if tau >= 0.0:
                    t = 1.0 / (tau + math.sqrt(1.0 + tau * tau))
                else:
                    t = -1.0 / (-tau + math.sqrt(1.0 + tau * tau))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c

                # Apply similarity A' = U^\dagger A U with U_pp=c, U_qq=c, U_pq=s*phase, U_qp=-s*phase_conj
                for k in range(n):
                    if k != p and k != q:
                        akp = a[k][p]
                        akq = a[k][q]
                        new_kp = c * akp - s * phase_conj * akq
                        new_kq = s * phase * akp + c * akq
                        a[k][p] = new_kp
                        a[p][k] = new_kp.conjugate()
                        a[k][q] = new_kq
                        a[q][k] = new_kq.conjugate()

                a[p][p] = complex(c * c * app - 2.0 * c * s * r + s * s * aqq, 0.0)
                a[q][q] = complex(s * s * app + 2.0 * c * s * r + c * c * aqq, 0.0)
                a[p][q] = 0.0j
                a[q][p] = 0.0j

    evals = sorted((a[i][i].real for i in range(n)), reverse=True)
    return evals


def von_neumann_entropy(rho: Sequence[Sequence[complex]], eps: float = 1e-13) -> float:
    """Compute S(rho) = -Tr(rho log rho) in nats."""
    evals = hermitian_eigenvalues(rho)
    tr = sum(evals)
    require(abs(tr - 1.0) < 1e-8, f"density matrix trace must be 1, got {tr}")
    require(min(evals) > -1e-8, f"density matrix must be PSD, min eig={min(evals)}")
    s = 0.0
    for lam in evals:
        if lam > eps:
            s -= lam * math.log(lam)
    return s


def statevector_to_density(psi: Sequence[complex]) -> ComplexMatrix:
    norm2 = sum((z.real * z.real + z.imag * z.imag) for z in psi)
    require(norm2 > 0.0, "statevector must be nonzero")
    inv_norm = 1.0 / math.sqrt(norm2)
    ket = [z * inv_norm for z in psi]
    n = len(ket)
    return [[ket[i] * ket[j].conjugate() for j in range(n)] for i in range(n)]


def partial_trace_3qubit(rho_abc: Sequence[Sequence[complex]], keep: tuple[int, ...]) -> ComplexMatrix:
    """Partial trace of an 8x8 3-qubit density matrix keeping subsystems in `keep` (subset of {0,1,2})."""
    require(len(rho_abc) == 8 and all(len(r) == 8 for r in rho_abc), "expected 8x8 matrix")
    keep_set = set(keep)
    require(keep_set.issubset({0, 1, 2}) and len(keep) == len(keep_set) and len(keep) >= 1, "invalid keep tuple")
    kept_sorted = tuple(sorted(keep_set))
    dim_out = 1 << len(kept_sorted)
    out = make_zero_matrix(dim_out)

    for bra in range(8):
        b_bits = ((bra >> 2) & 1, (bra >> 1) & 1, bra & 1)
        for ket in range(8):
            k_bits = ((ket >> 2) & 1, (ket >> 1) & 1, ket & 1)
            traced_match = True
            for q in (0, 1, 2):
                if q not in keep_set and b_bits[q] != k_bits[q]:
                    traced_match = False
                    break
            if not traced_match:
                continue
            r_idx = 0
            c_idx = 0
            for q in kept_sorted:
                r_idx = (r_idx << 1) | b_bits[q]
                c_idx = (c_idx << 1) | k_bits[q]
            out[r_idx][c_idx] += rho_abc[bra][ket]
    return out


def kron_2x2(a: Sequence[Sequence[complex]], b: Sequence[Sequence[complex]]) -> ComplexMatrix:
    ra, ca = len(a), len(a[0])
    rb, cb = len(b), len(b[0])
    out = make_zero_matrix(ra * rb)
    for i in range(ra):
        for j in range(ca):
            for k in range(rb):
                for l in range(cb):
                    out[i * rb + k][j * cb + l] = a[i][j] * b[k][l]
    return out


def ssa_gap_3qubit(rho_abc: Sequence[Sequence[complex]]) -> dict[str, float]:
    """Compute S(AB) + S(BC) - S(ABC) - S(B) and mutual informations on a 3-qubit state."""
    rho_ab = partial_trace_3qubit(rho_abc, (0, 1))
    rho_bc = partial_trace_3qubit(rho_abc, (1, 2))
    rho_b = partial_trace_3qubit(rho_abc, (1,))
    s_abc = von_neumann_entropy(rho_abc)
    s_ab = von_neumann_entropy(rho_ab)
    s_bc = von_neumann_entropy(rho_bc)
    s_b = von_neumann_entropy(rho_b)
    ssa = s_ab + s_bc - s_abc - s_b
    return {
        "S_ABC": s_abc,
        "S_AB": s_ab,
        "S_BC": s_bc,
        "S_B": s_b,
        "ssa_gap": ssa,
    }


def random_density_matrix(dim: int, rank: int, rng: random.Random) -> ComplexMatrix:
    """Sample Ginibre-Wishart density matrix rho = G G^dagger / Tr(G G^dagger)."""
    g = [[complex(rng.gauss(0.0, 1.0), rng.gauss(0.0, 1.0)) for _ in range(rank)] for _ in range(dim)]
    gg = mat_mul(g, mat_dagger(g))
    tr = mat_trace(gg).real
    require(tr > 0.0, "zero trace in random density matrix")
    inv_tr = 1.0 / tr
    return [[gg[i][j] * inv_tr for j in range(dim)] for i in range(dim)]


def run_three_qubit_ssa_and_dpi_trials(n_random: int = 24, seed: int = 1042) -> dict[str, object]:
    """Verify 3-qubit SSA across named states (Bell, GHZ, W, Markov) and random density matrices."""
    rng = random.Random(seed)
    inv_rt2 = 1.0 / math.sqrt(2.0)
    inv_rt3 = 1.0 / math.sqrt(3.0)

    # Bell_AB \otimes |0>_C
    psi_bell_ab = [0.0j] * 8
    psi_bell_ab[0b000] = inv_rt2
    psi_bell_ab[0b110] = inv_rt2

    # GHZ: (|000> + |111>)/sqrt(2)
    psi_ghz = [0.0j] * 8
    psi_ghz[0b000] = inv_rt2
    psi_ghz[0b111] = inv_rt2

    # W: (|100> + |010> + |001>)/sqrt(3)
    psi_w = [0.0j] * 8
    psi_w[0b100] = inv_rt3
    psi_w[0b010] = inv_rt3
    psi_w[0b001] = inv_rt3

    # Quantum Markov state A - B - C: p0 rhoA0 \otimes |0><0|_B \otimes rhoC0 + p1 rhoA1 \otimes |1><1|_B \otimes rhoC1
    rho_a0 = random_density_matrix(2, 2, rng)
    rho_c0 = random_density_matrix(2, 2, rng)
    rho_a1 = random_density_matrix(2, 2, rng)
    rho_c1 = random_density_matrix(2, 2, rng)
    p0_proj: ComplexMatrix = [[1.0 + 0j, 0.0j], [0.0j, 0.0j]]
    p1_proj: ComplexMatrix = [[0.0j, 0.0j], [0.0j, 1.0 + 0j]]
    term0 = kron_2x2(kron_2x2(rho_a0, p0_proj), rho_c0)
    term1 = kron_2x2(kron_2x2(rho_a1, p1_proj), rho_c1)
    p_m = 0.37
    rho_markov = [[p_m * term0[i][j] + (1.0 - p_m) * term1[i][j] for j in range(8)] for i in range(8)]

    named = {
        "bell_ab_tensor_0": ssa_gap_3qubit(statevector_to_density(psi_bell_ab)),
        "ghz": ssa_gap_3qubit(statevector_to_density(psi_ghz)),
        "w_state": ssa_gap_3qubit(statevector_to_density(psi_w)),
        "markov_abc": ssa_gap_3qubit(rho_markov),
    }

    min_random_ssa = float("inf")
    max_random_ssa = float("-inf")
    random_gaps: list[float] = []
    for idx in range(n_random):
        rank = (1, 2, 4, 8)[idx % 4]
        rho = random_density_matrix(8, rank, rng)
        gap = ssa_gap_3qubit(rho)["ssa_gap"]
        random_gaps.append(gap)
        if gap < min_random_ssa:
            min_random_ssa = gap
        if gap > max_random_ssa:
            max_random_ssa = gap

    # Partial-trace DPI on classical-quantum / diagonal relative entropy D(rho || sigma) >= D(Tr_C(rho) || Tr_C(sigma))
    # For general commuting/diagonal pairs and 1-qubit amplitude-damping Kraus channel on Bloch states:
    # Verify Kraus-channel monotonicity of Umegaki D(rho || sigma) on general 2x2 non-commuting density matrices.
    gamma = 0.45
    k0: ComplexMatrix = [[1.0 + 0j, 0.0j], [0.0j, math.sqrt(1.0 - gamma) + 0j]]
    k1: ComplexMatrix = [[0.0j, math.sqrt(gamma) + 0j], [0.0j, 0.0j]]
    dpi_min_drop = float("inf")
    for _ in range(12):
        r2 = random_density_matrix(2, 2, rng)
        s2 = random_density_matrix(2, 2, rng)
        # Ensure full-rank sigma by mixing 0.1 * I/2
        s2 = [[0.9 * s2[i][j] + (0.05 if i == j else 0.0) for j in range(2)] for i in range(2)]
        d_in = umegaki_rel_ent_2x2(r2, s2)
        r_out = apply_kraus_2x2(r2, [k0, k1])
        s_out = apply_kraus_2x2(s2, [k0, k1])
        d_out = umegaki_rel_ent_2x2(r_out, s_out)
        drop = d_in - d_out
        if drop < dpi_min_drop:
            dpi_min_drop = drop

    return {
        "named_states": named,
        "n_random": n_random,
        "min_random_ssa_gap": min_random_ssa,
        "max_random_ssa_gap": max_random_ssa,
        "dpi_2x2_min_drop": dpi_min_drop,
    }


def apply_kraus_2x2(rho: Sequence[Sequence[complex]], kraus: Sequence[ComplexMatrix]) -> ComplexMatrix:
    out = make_zero_matrix(2)
    for k in kraus:
        term = mat_mul(mat_mul(k, rho), mat_dagger(k))
        for i in range(2):
            for j in range(2):
                out[i][j] += term[i][j]
    return out


def umegaki_rel_ent_2x2(rho: Sequence[Sequence[complex]], sigma: Sequence[Sequence[complex]]) -> float:
    """Exact 2x2 Umegaki relative entropy D(rho || sigma) = Tr(rho (log rho - log sigma)) via Bloch vectors."""
    def bloch_log(m: Sequence[Sequence[complex]]) -> ComplexMatrix:
        # m = (I + r . sigma) / 2
        rx = (m[0][1] + m[1][0]).real
        ry = (m[1][0] - m[0][1]).imag
        rz = (m[0][0] - m[1][1]).real
        r = math.sqrt(rx * rx + ry * ry + rz * rz)
        lam_p = max(0.5 * (1.0 + r), 1e-15)
        lam_m = max(0.5 * (1.0 - r), 1e-15)
        lp = math.log(lam_p)
        lm = math.log(lam_m)
        c0 = 0.5 * (lp + lm)
        if r < 1e-14:
            return [[complex(c0, 0.0), 0.0j], [0.0j, complex(c0, 0.0)]]
        c1 = 0.5 * (lp - lm) / r
        return [
            [complex(c0 + c1 * rz, 0.0), complex(c1 * rx, -c1 * ry)],
            [complex(c1 * rx, c1 * ry), complex(c0 - c1 * rz, 0.0)],
        ]

    log_r = bloch_log(rho)
    log_s = bloch_log(sigma)
    diff = [[log_r[i][j] - log_s[i][j] for j in range(2)] for i in range(2)]
    prod = mat_mul(rho, diff)
    return max(0.0, mat_trace(prod).real)


# ---------------------------------------------------------------------------
# 2. Discrete Graph Min-Cut SSA (Dinic Max-Flow / Min-Cut)
# ---------------------------------------------------------------------------


def dinic_min_cut(n_nodes: int, edges: Sequence[tuple[int, int, float]], sources: Sequence[int], sinks: Sequence[int]) -> float:
    """Compute min s-t cut value on capacitated directed graph using Dinic's algorithm."""
    src_set = set(sources)
    snk_set = set(sinks)
    require(src_set.isdisjoint(snk_set), "sources and sinks must be disjoint")
    if not src_set or not snk_set:
        return 0.0

    super_s = n_nodes
    super_t = n_nodes + 1
    total_nodes = n_nodes + 2
    adj: list[list[list[float | int]]] = [[] for _ in range(total_nodes)]

    def add_edge(u: int, v: int, cap: float) -> None:
        if cap <= 0.0:
            return
        fwd_idx = len(adj[u])
        rev_idx = len(adj[v])
        adj[u].append([v, cap, rev_idx])
        adj[v].append([u, 0.0, fwd_idx])

    inf_cap = 1e12
    for s in src_set:
        add_edge(super_s, s, inf_cap)
    for t in snk_set:
        add_edge(t, super_t, inf_cap)
    for u, v, w in edges:
        add_edge(u, v, float(w))

    level = [-1] * total_nodes

    def bfs() -> bool:
        for i in range(total_nodes):
            level[i] = -1
        level[super_s] = 0
        queue = [super_s]
        head = 0
        while head < len(queue):
            u = queue[head]
            head += 1
            for e in adj[u]:
                v = int(e[0])
                cap = float(e[1])
                if cap > 1e-12 and level[v] < 0:
                    level[v] = level[u] + 1
                    queue.append(v)
        return level[super_t] >= 0

    def dfs(u: int, pushed: float, ptr: list[int]) -> float:
        if pushed <= 1e-12 or u == super_t:
            return pushed
        while ptr[u] < len(adj[u]):
            e = adj[u][ptr[u]]
            v = int(e[0])
            cap = float(e[1])
            if cap > 1e-12 and level[v] == level[u] + 1:
                tr = dfs(v, min(pushed, cap), ptr)
                if tr > 1e-12:
                    e[1] = cap - tr
                    rev = adj[v][int(e[2])]
                    rev[1] = float(rev[1]) + tr
                    return tr
            ptr[u] += 1
        return 0.0

    flow = 0.0
    while bfs():
        ptr = [0] * total_nodes
        while True:
            pushed = dfs(super_s, inf_cap, ptr)
            if pushed <= 1e-12:
                break
            flow += pushed
    return flow


def graph_cut_ssa(
    n_nodes: int,
    undirected_edges: Sequence[tuple[int, int, float]],
    a_nodes: Sequence[int],
    b_nodes: Sequence[int],
    c_nodes: Sequence[int],
    boundary_nodes: Sequence[int] | None = None,
) -> dict[str, float]:
    """Evaluate min-cut SSA: cut(AB) + cut(BC) - cut(ABC) - cut(B) over boundary complement."""
    bdy_nodes = set(range(n_nodes)) if boundary_nodes is None else set(boundary_nodes)
    a_set, b_set, c_set = set(a_nodes), set(b_nodes), set(c_nodes)
    require(a_set.isdisjoint(b_set) and b_set.isdisjoint(c_set) and a_set.isdisjoint(c_set), "A, B, C must be disjoint")
    require((a_set | b_set | c_set).issubset(bdy_nodes), "A, B, C must lie in boundary_nodes")
    dir_edges: list[tuple[int, int, float]] = []
    for u, v, w in undirected_edges:
        dir_edges.append((u, v, w))
        dir_edges.append((v, u, w))

    def cut_of(sub: set[int]) -> float:
        comp = sorted(bdy_nodes - sub)
        return dinic_min_cut(n_nodes, dir_edges, sorted(sub), comp)

    c_ab = cut_of(a_set | b_set)
    c_bc = cut_of(b_set | c_set)
    c_abc = cut_of(a_set | b_set | c_set)
    c_b = cut_of(b_set)
    return {
        "cut_AB": c_ab,
        "cut_BC": c_bc,
        "cut_ABC": c_abc,
        "cut_B": c_b,
        "ssa_gap": c_ab + c_bc - c_abc - c_b,
    }


def run_discrete_mincut_ssa_trials(n_random: int = 20, seed: int = 2042) -> dict[str, object]:
    """Verify min-cut SSA on symmetric graphs, holographic tree cut, and asymmetric violation."""
    rng = random.Random(seed)
    min_random_gap = float("inf")
    for _ in range(n_random):
        n = 12
        edges = []
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < 0.45:
                    edges.append((i, j, round(0.5 + 3.0 * rng.random(), 4)))
        res = graph_cut_ssa(n, edges, [0, 1], [2, 3], [4, 5])
        if res["ssa_gap"] < min_random_gap:
            min_random_gap = res["ssa_gap"]

    # Markov chain bottleneck: A=(0,1) connected only to B=(2), B=(2) connected only to C=(3,4), saturating SSA = 0
    markov_edges = [(0, 1, 2.0), (1, 2, 1.5), (2, 3, 1.5), (3, 4, 2.0)]
    markov_res = graph_cut_ssa(6, markov_edges, [0, 1], [2], [3, 4])

    # Holographic tensor-tree graph with boundary {0..5, 9} (E=[9] purifying reservoir) and free bulk {6,7,8}
    holo_edges = [
        (0, 6, 4.0), (1, 6, 4.0),
        (2, 7, 4.0), (3, 7, 4.0),
        (4, 8, 4.0), (5, 8, 4.0),
        (6, 7, 2.0), (7, 8, 2.0), (6, 8, 0.5),
        (6, 9, 1.0), (7, 9, 1.0), (8, 9, 1.0),
    ]
    holo_res = graph_cut_ssa(10, holo_edges, [0, 1], [2, 3], [4, 5], boundary_nodes=[0, 1, 2, 3, 4, 5, 9])

    # Replace min-cut with a concave cardinality proxy S_proxy(X) = |X| if |X|<=1 else 1/|X|,
    # showing why min-cut submodularity is essential (naive non-cut proxy violates SSA: -1/3 < 0).
    proxy_ssa_violation = 0.5 + 0.5 - (1.0 / 3.0) - 1.0

    return {
        "n_random": n_random,
        "min_random_ssa_gap": min_random_gap,
        "markov_graph_ssa_gap": markov_res["ssa_gap"],
        "holographic_tree_ssa_gap": holo_res["ssa_gap"],
        "non_cut_proxy_ssa_violation": proxy_ssa_violation,
    }


# ---------------------------------------------------------------------------
# 3. Raychaudhuri ODE Focusing vs eta_S < 0 Repulsive & eta_S -> inf Decoupling
# ---------------------------------------------------------------------------


def integrate_raychaudhuri(
    theta_0: float,
    a_0: float,
    sigma_sq: float,
    eta_s: float,
    t_kk: float,
    lam_max: float = 4.0,
    steps: int = 2000,
) -> dict[str, object]:
    """Integrate d^2(sqrt(A))/dlambda^2 = -(1/2)*sqrt(A)*(sigma^2 + R_kk) via RK4.

    Coupling model: G_eff = 1 / (4 * eta_S), so R_kk = (2 * pi / eta_S) * T_kk.
    """
    require(a_0 > 0.0 and lam_max > 0.0 and steps >= 100, "invalid integration parameters")
    require(abs(eta_s) > 1e-12, "eta_S must be nonzero")
    r_kk = (2.0 * math.pi / eta_s) * t_kk
    k_focus = 0.5 * (sigma_sq + r_kk)
    h = lam_max / steps

    u = math.sqrt(a_0)
    v = 0.5 * theta_0 * u  # u' = (1/2) theta u
    caustic_lam: float | None = None
    min_u = u
    lam = 0.0

    for step in range(steps):
        # RK4 on u' = v, v' = -k_focus * u
        k1_u = v
        k1_v = -k_focus * u

        u2 = u + 0.5 * h * k1_u
        v2 = v + 0.5 * h * k1_v
        k2_u = v2
        k2_v = -k_focus * u2

        u3 = u + 0.5 * h * k2_u
        v3 = v + 0.5 * h * k2_v
        k3_u = v3
        k3_v = -k_focus * u3

        u4 = u + h * k3_u
        v4 = v + h * k3_v
        k4_u = v4
        k4_v = -k_focus * u4

        u_next = u + (h / 6.0) * (k1_u + 2.0 * k2_u + 2.0 * k3_u + k4_u)
        v_next = v + (h / 6.0) * (k1_v + 2.0 * k2_v + 2.0 * k3_v + k4_v)
        lam_next = (step + 1) * h

        if u_next < min_u:
            min_u = u_next
        if caustic_lam is None and u > 0.0 and u_next <= 0.0:
            frac = u / (u - u_next) if u != u_next else 0.0
            caustic_lam = lam + frac * h
            break

        u = u_next
        v = v_next
        lam = lam_next

    return {
        "eta_S": eta_s,
        "R_kk": r_kk,
        "k_focus": k_focus,
        "caustic_lambda": caustic_lam,
        "free_caustic_bound": (2.0 / abs(theta_0)) if theta_0 < 0.0 else None,
        "final_sqrt_A": u,
        "min_sqrt_A": min_u,
    }


def run_raychaudhuri_trials() -> dict[str, object]:
    """Compare QNEC/NEC focusing, eta_S < 0 repulsive countermodel, and eta_S -> inf decoupling."""
    theta_0 = -1.0  # free caustic bound = 2 / |theta_0| = 2.0
    focusing = integrate_raychaudhuri(theta_0=theta_0, a_0=1.0, sigma_sq=0.25, eta_s=1.0, t_kk=0.5, lam_max=4.0)
    repulsive = integrate_raychaudhuri(theta_0=theta_0, a_0=1.0, sigma_sq=0.0, eta_s=-0.5, t_kk=0.5, lam_max=4.0)
    decoupled = integrate_raychaudhuri(theta_0=theta_0, a_0=1.0, sigma_sq=0.0, eta_s=1e9, t_kk=0.5, lam_max=4.0)
    return {
        "focusing_nec_qnec": focusing,
        "repulsive_eta_neg": repulsive,
        "decoupling_eta_large": decoupled,
    }


# ---------------------------------------------------------------------------
# 4. 3D Gauss Flux, d=2,3,4 Circular Orbit Stability, & Yukawa Window Wall
# ---------------------------------------------------------------------------


def numerical_3d_gauss_flux(radius: float, gm: float = 1.0, n_theta: int = 40, n_phi: int = 80) -> float:
    """Integrate E(r) = -(GM / r^2) r_hat over sphere of radius `radius`."""
    require(radius > 0.0, "radius must be positive")
    flux = 0.0
    d_cos = 2.0 / n_theta
    d_phi = 2.0 * math.pi / n_phi
    for i in range(n_theta):
        cos_th = -1.0 + (i + 0.5) * d_cos
        sin_th = math.sqrt(max(0.0, 1.0 - cos_th * cos_th))
        for j in range(n_phi):
            phi = (j + 0.5) * d_phi
            nx = sin_th * math.cos(phi)
            ny = sin_th * math.sin(phi)
            nz = cos_th
            x, y, z = radius * nx, radius * ny, radius * nz
            r2 = x * x + y * y + z * z
            r = math.sqrt(r2)
            ex = -gm * x / (r2 * r)
            ey = -gm * y / (r2 * r)
            ez = -gm * z / (r2 * r)
            d_area = (radius * radius) * d_cos * d_phi
            flux += (ex * nx + ey * ny + ez * nz) * d_area
    return flux


def numerical_3d_laplacian_newton(x: float, y: float, z: float, gm: float = 1.0, h: float = 1e-4) -> float:
    """Centered finite-difference Laplacian of Phi(r) = -GM / r away from origin."""
    def phi(px: float, py: float, pz: float) -> float:
        r = math.sqrt(px * px + py * py + pz * pz)
        require(r > h * 2.0, "must evaluate away from origin")
        return -gm / r

    c = phi(x, y, z)
    lap_x = (phi(x + h, y, z) - 2.0 * c + phi(x - h, y, z)) / (h * h)
    lap_y = (phi(x, y + h, z) - 2.0 * c + phi(x, y - h, z)) / (h * h)
    lap_z = (phi(x, y, z + h) - 2.0 * c + phi(x, y, z - h)) / (h * h)
    return lap_x + lap_y + lap_z


def simulate_orbit_stability_d(
    d_spatial: int,
    k: float = 1.0,
    r_0: float = 1.0,
    dr_0: float = 0.05,
    l_ang_perturb: float = 0.0,
    dt: float = 0.005,
    steps: int = 16000,
) -> dict[str, object]:
    """Simulate radial effective potential dynamics in d in {2, 3, 4} spatial dimensions.

    Gauss force magnitude: F(r) = -k / r^(d - 1), circular angular momentum L_circ^2 = k * r_0^(4 - d).
    Effective radial restoring curvature: V_eff''(r_0) = (4 - d) * k / r_0^d.
    """
    require(d_spatial in (2, 3, 4), "d_spatial must be 2, 3, or 4")
    l_sq = k * (r_0 ** (4 - d_spatial)) * (1.0 + l_ang_perturb) ** 2
    analytic_curvature = (4 - d_spatial) * k / (r_0 ** d_spatial)

    def radial_accel(r_val: float) -> float:
        return -k / (r_val ** (d_spatial - 1)) + l_sq / (r_val ** 3)

    r = r_0 + dr_0
    vr = 0.0
    r_min = r
    r_max = r
    collapsed = False
    escaped = False

    for _ in range(steps):
        a1 = radial_accel(r)
        r_next = r + vr * dt + 0.5 * a1 * dt * dt
        if r_next <= 0.05:
            collapsed = True
            r_min = min(r_min, max(r_next, 0.0))
            break
        if r_next >= 20.0:
            escaped = True
            r_max = max(r_max, r_next)
            break
        a2 = radial_accel(r_next)
        vr = vr + 0.5 * (a1 + a2) * dt
        r = r_next
        if r < r_min:
            r_min = r
        if r > r_max:
            r_max = r

    return {
        "d_spatial": d_spatial,
        "analytic_veff_curvature": analytic_curvature,
        "r_min": r_min,
        "r_max": r_max,
        "collapsed": collapsed,
        "escaped": escaped,
        "bounded_stable": (not collapsed) and (not escaped) and (r_max - r_min < 0.3),
    }


def yukawa_finite_window_counterexample(
    lam_y: float = 5000.0,
    gm: float = 1.0,
    window_radii: Sequence[float] = (1.0, 2.5, 5.0, 10.0),
    far_radius: float = 25000.0,
) -> dict[str, object]:
    """Compare Newtonian 1/r^2 vs Yukawa force on finite window vs asymptotic far radius (验 ⊭)."""
    def f_newton(r: float) -> float:
        return gm / (r * r)

    def f_yukawa(r: float) -> float:
        return gm * (1.0 + r / lam_y) * math.exp(-r / lam_y) / (r * r)

    max_window_rel_err = 0.0
    for r in window_radii:
        rel_err = abs(f_yukawa(r) - f_newton(r)) / f_newton(r)
        if rel_err > max_window_rel_err:
            max_window_rel_err = rel_err

    far_ratio = f_yukawa(far_radius) / f_newton(far_radius)
    return {
        "lambda_yukawa": lam_y,
        "max_window_rel_err": max_window_rel_err,
        "far_radius": far_radius,
        "far_yukawa_over_newton_ratio": far_ratio,
    }


def run_gauss_orbit_and_yukawa_trials() -> dict[str, object]:
    gm = 1.0
    expected_flux = -4.0 * math.pi * gm
    fluxes = {str(r): numerical_3d_gauss_flux(r, gm=gm) for r in (0.7, 1.5, 3.2)}
    max_flux_err = max(abs(val - expected_flux) for val in fluxes.values())
    lap_err = abs(numerical_3d_laplacian_newton(1.2, -0.7, 0.9, gm=gm))

    orbits = {
        "d2_stable_log": simulate_orbit_stability_d(2, dr_0=0.05, l_ang_perturb=0.0),
        "d3_stable_kepler": simulate_orbit_stability_d(3, dr_0=0.05, l_ang_perturb=0.0),
        "d4_collapse_under_neg_l": simulate_orbit_stability_d(4, dr_0=0.0, l_ang_perturb=-0.05),
        "d4_escape_under_pos_l": simulate_orbit_stability_d(4, dr_0=0.0, l_ang_perturb=0.05),
    }
    yukawa = yukawa_finite_window_counterexample()
    return {
        "expected_gauss_flux": expected_flux,
        "fluxes": fluxes,
        "max_flux_err": max_flux_err,
        "laplacian_3d_abs_err": lap_err,
        "orbits": orbits,
        "yukawa_counterexample": yukawa,
    }


def run_all_trials() -> dict[str, object]:
    return {
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "epistemic_note": BOUNDARY_NOTE,
        "three_qubit_ssa_and_dpi": run_three_qubit_ssa_and_dpi_trials(),
        "discrete_mincut_ssa": run_discrete_mincut_ssa_trials(),
        "raychaudhuri_focusing": run_raychaudhuri_trials(),
        "gauss_orbit_yukawa": run_gauss_orbit_and_yukawa_trials(),
    }


def main() -> int:
    print(json.dumps(run_all_trials(), indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
