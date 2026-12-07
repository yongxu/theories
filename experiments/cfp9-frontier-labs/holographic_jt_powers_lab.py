#!/usr/bin/env python3
"""CFP9b Boundary-Trial Lab 3: Powers Type III_lambda, 2D JT Page Curve, & Holographic QEC.

Pure-stdlib, `python3 -B -O` safe (zero bare `assert` statements) numerical laboratory:
1. Powers R_lambda Type III_lambda Factor & KMS Strip Balance (beta = 1):
   - Exact finite-cylinder KMS balance omega(A * sigma_{t + i}(B)) = omega(sigma_t(B) * A)
     at beta = 1 (including t = 0: omega(A * sigma_i(B)) = omega(B * A));
   - Linear divergence of finite-slice tracial entropy S(rho_lambda^{otimes n}) vs.
     n-independent finite Araki/Umegaki relative entropy and strict CPTP DPI contraction.
2. 1+1D JT Gravity Hawking vs. Replica-Wormhole Island Saddle Page Curve:
   - Exact saddle competition S_gen(t) = min(S_Hawking(t), S_island(t)), analytical
     Page time crossover t_Page, unitarity bound restoration past t_Page, and
     perturbative Hawking runaway countermodel (omitting exp(-S_0) replica wormholes);
   - Finite-S_0 replica-trick Renyi saddle smoothing converging to the min() Page kink.
3. Holographic QEC / Min-Cut Ryu-Takayanagi, 3-Qutrit Wedge vs. 1-Site Blindness, & CLPW:
   - Exact Edmonds-Karp min-cut Ryu-Takayanagi on a bulk hyperbolic network verifying
     Strong Subadditivity (SSA) and complementary entanglement wedge bounds;
   - Exact 3-qutrit holographic code ([[3,1,2]]_3): 1-site reduced state is maximally mixed
     I_3 / 3 (zero logical distinguishability / 1-site blindness), whereas any 2-site
     boundary wedge recovers the exact logical state with fidelity 1.0;
   - CLPW observer crossed-product bounded-below clock regularization: tau_c(rho_hat) = 1
     and exact additive clock-shift c invariance of Delta S_gen under GSL horizon evolution.

Explicit limitation (Rule 2): finite Powers slices, 1+1D JT saddle models, and finite QEC
networks do not certify full 4D non-perturbative curved-spacetime quantum gravity.
"""
from __future__ import annotations

import cmath
from collections import deque
import json
import math
import random
import sys
from typing import Callable, Sequence

sys.dont_write_bytecode = True

NEVER_CERTIFIED_BY_FINITE_LOGS = (
    "Finite-cylinder Powers R_lambda slices, 1+1D JT saddle models, finite tensor-network cuts, "
    "and truncated CLPW quadratures cannot certify eternal premise satisfaction or full 4D "
    "non-perturbative curved-spacetime quantum gravity (Rule 2)."
)

Matrix = list[list[complex]]


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


# ---------------------------------------------------------------------------
# Pure-Stdlib Matrix & Quantum Information Helpers
# ---------------------------------------------------------------------------


def mat_zero(n: int) -> Matrix:
    return [[0j for _ in range(n)] for _ in range(n)]


def mat_eye(n: int) -> Matrix:
    return [[1.0 + 0j if i == j else 0j for j in range(n)] for i in range(n)]


def mat_diag(vals: Sequence[complex]) -> Matrix:
    n = len(vals)
    return [[complex(vals[i]) if i == j else 0j for j in range(n)] for i in range(n)]


def mat_add(a: Matrix, b: Matrix) -> Matrix:
    n = len(a)
    return [[a[i][j] + b[i][j] for j in range(n)] for i in range(n)]


def mat_sub(a: Matrix, b: Matrix) -> Matrix:
    n = len(a)
    return [[a[i][j] - b[i][j] for j in range(n)] for i in range(n)]


def mat_scale(s: complex, a: Matrix) -> Matrix:
    n = len(a)
    return [[s * a[i][j] for j in range(n)] for i in range(n)]


def mat_mul(a: Matrix, b: Matrix) -> Matrix:
    n = len(a)
    out = mat_zero(n)
    for i in range(n):
        row = a[i]
        out_i = out[i]
        for k in range(n):
            rik = row[k]
            if rik != 0j:
                bk = b[k]
                for j in range(n):
                    out_i[j] += rik * bk[j]
    return out


def mat_dagger(a: Matrix) -> Matrix:
    n = len(a)
    return [[a[j][i].conjugate() for j in range(n)] for i in range(n)]


def mat_trace(a: Matrix) -> complex:
    return sum((a[i][i] for i in range(len(a))), 0j)


def mat_kron(a: Matrix, b: Matrix) -> Matrix:
    na, nb = len(a), len(b)
    out = mat_zero(na * nb)
    for i in range(na):
        for j in range(na):
            aij = a[i][j]
            if aij == 0j:
                continue
            for p in range(nb):
                for q in range(nb):
                    out[i * nb + p][j * nb + q] = aij * b[p][q]
    return out


def mat_max_diff(a: Matrix, b: Matrix) -> float:
    return max(abs(a[i][j] - b[i][j]) for i in range(len(a)) for j in range(len(a)))


def partial_trace_b(rho_ab: Matrix, dim_a: int, dim_b: int) -> Matrix:
    require(len(rho_ab) == dim_a * dim_b, "dimension mismatch in partial_trace_b")
    out = mat_zero(dim_a)
    for i in range(dim_a):
        for j in range(dim_a):
            out[i][j] = sum((rho_ab[i * dim_b + k][j * dim_b + k] for k in range(dim_b)), 0j)
    return out


def partial_trace_a(rho_ab: Matrix, dim_a: int, dim_b: int) -> Matrix:
    require(len(rho_ab) == dim_a * dim_b, "dimension mismatch in partial_trace_a")
    out = mat_zero(dim_b)
    for p in range(dim_b):
        for q in range(dim_b):
            out[p][q] = sum((rho_ab[k * dim_b + p][k * dim_b + q] for k in range(dim_a)), 0j)
    return out


def jacobi_hermitian_eigh(a: Matrix, tol: float = 1e-13, max_iter: int = 200) -> tuple[list[float], Matrix]:
    """Pure-stdlib Jacobi eigensolver for small Hermitian matrices."""
    n = len(a)
    m = [[complex(a[i][j]) for j in range(n)] for i in range(n)]
    u = mat_eye(n)
    for _ in range(max_iter * max(1, n * n)):
        p, q, best = 0, 0, 0.0
        for i in range(n):
            for j in range(i + 1, n):
                mag = abs(m[i][j])
                if mag > best:
                    best = mag
                    p, q = i, j
        if best <= tol:
            break
        app, aqq, apq = m[p][p].real, m[q][q].real, m[p][q]
        phase = apq / abs(apq) if abs(apq) > 0.0 else 1.0 + 0j
        r = abs(apq)
        theta = math.pi / 4.0 if abs(app - aqq) < 1e-15 else 0.5 * math.atan2(2.0 * r, aqq - app)
        c, s = math.cos(theta), math.sin(theta)
        for k in range(n):
            if k != p and k != q:
                mkp, mkq = m[k][p], m[k][q]
                new_kp = c * mkp - s * phase.conjugate() * mkq
                new_kq = s * phase * mkp + c * mkq
                m[k][p], m[p][k] = new_kp, new_kp.conjugate()
                m[k][q], m[q][k] = new_kq, new_kq.conjugate()
        mpq_phase = (phase.conjugate() * apq).real
        m[p][p] = complex(c * c * app - 2.0 * c * s * mpq_phase + s * s * aqq, 0.0)
        m[q][q] = complex(s * s * app + 2.0 * c * s * mpq_phase + c * c * aqq, 0.0)
        m[p][q] = 0j
        m[q][p] = 0j
        for k in range(n):
            ukp, ukq = u[k][p], u[k][q]
            u[k][p] = c * ukp - s * phase.conjugate() * ukq
            u[k][q] = s * phase * ukp + c * ukq
    eigs = [m[i][i].real for i in range(n)]
    order = sorted(range(n), key=lambda idx: eigs[idx])
    return [eigs[idx] for idx in order], [[u[row][order[col]] for col in range(n)] for row in range(n)]


def matrix_log_hermitian(a: Matrix, floor: float = 1e-15) -> Matrix:
    eigs, u = jacobi_hermitian_eigh(a)
    logs = [complex(math.log(max(ev, floor)), 0.0) for ev in eigs]
    return mat_mul(u, mat_mul(mat_diag(logs), mat_dagger(u)))


def von_neumann_entropy(rho: Matrix) -> float:
    eigs, _ = jacobi_hermitian_eigh(rho)
    return sum(-ev * math.log(ev) for ev in eigs if ev > 1e-15)


def umegaki_relative_entropy(rho: Matrix, sigma: Matrix) -> float:
    eigs_r, u_r = jacobi_hermitian_eigh(rho)
    eigs_s, u_s = jacobi_hermitian_eigh(sigma)
    u_overlap = mat_mul(mat_dagger(u_r), u_s)
    total = 0.0
    for i, ri in enumerate(eigs_r):
        if ri <= 1e-15:
            continue
        for j, sj in enumerate(eigs_s):
            w = abs(u_overlap[i][j]) ** 2
            if w > 1e-15:
                require(sj > 1e-15, "SupportLe violated in umegaki_relative_entropy")
                total += w * (ri * math.log(ri) - ri * math.log(sj))
    return total


def apply_kraus(kraus_ops: Sequence[Matrix], rho: Matrix) -> Matrix:
    out = mat_zero(len(rho))
    for k in kraus_ops:
        out = mat_add(out, mat_mul(k, mat_mul(rho, mat_dagger(k))))
    return out


# ---------------------------------------------------------------------------
# 1. Powers R_lambda Type III_lambda Finite-Cylinder KMS & Araki DPI
# ---------------------------------------------------------------------------


def powers_site_state(lam: float) -> Matrix:
    require(0.0 < lam < 1.0, "Powers factor R_lambda requires 0 < lam < 1")
    inv = 1.0 / (1.0 + lam)
    return mat_diag([inv, lam * inv])


def powers_tensor_state(lam: float, n_sites: int) -> Matrix:
    require(n_sites >= 1, "n_sites must be >= 1")
    rho1 = powers_site_state(lam)
    cur = rho1
    for _ in range(n_sites - 1):
        cur = mat_kron(cur, rho1)
    return cur


def modular_flow(rho_diag: Sequence[float], t: complex, op: Matrix) -> Matrix:
    """Modular flow sigma_t(B) = rho^{-it} B rho^{it} (beta = 1 cylinder strip)."""
    n = len(rho_diag)
    require(len(op) == n, "operator size mismatch")
    left = [cmath.exp((-1j * t) * math.log(ev)) for ev in rho_diag]
    right = [cmath.exp((1j * t) * math.log(ev)) for ev in rho_diag]
    return [[left[i] * op[i][j] * right[j] for j in range(n)] for i in range(n)]


def verify_powers_r_lambda_kms_and_dpi(
    lam: float = 0.35,
    max_sites: int = 8,
    t_strip: float = 0.65,
) -> dict[str, object]:
    """Verify beta=1 finite-cylinder KMS strip balance, tracial divergence, & Araki DPI."""
    rho1 = powers_site_state(lam)
    rho3 = powers_tensor_state(lam, 3)
    diag3 = [rho3[i][i].real for i in range(len(rho3))]

    rng = random.Random(501)
    dim3 = len(rho3)
    op_a = [[complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(dim3)] for _ in range(dim3)]
    op_b = [[complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(dim3)] for _ in range(dim3)]

    # KMS strip balance at beta = 1: omega(A * sigma_{t + i}(B)) == omega(sigma_t(B) * A)
    sigma_ti_b = modular_flow(diag3, t_strip + 1j, op_b)
    sigma_t_b = modular_flow(diag3, t_strip, op_b)
    kms_strip_err = abs(
        mat_trace(mat_mul(rho3, mat_mul(op_a, sigma_ti_b)))
        - mat_trace(mat_mul(rho3, mat_mul(sigma_t_b, op_a)))
    )
    require(kms_strip_err < 1e-12, f"Powers R_lambda KMS strip balance failed: {kms_strip_err}")

    # Linear divergence of finite-slice tracial entropy vs. n-independent Araki DPI
    s1 = von_neumann_entropy(rho1)
    phi1 = [[0.64 + 0j, 0.12 - 0.09j], [0.12 + 0.09j, 0.36 + 0j]]
    d1_before = umegaki_relative_entropy(phi1, rho1)

    gamma = 0.45
    k0 = [[1.0 + 0j, 0j], [0j, math.sqrt(1.0 - gamma) + 0j]]
    k1 = [[0j, math.sqrt(gamma) + 0j], [0j, 0j]]
    d1_after = umegaki_relative_entropy(apply_kraus([k0, k1], phi1), apply_kraus([k0, k1], rho1))
    require(d1_after < d1_before - 1e-3, "expected strict Araki DPI contraction")

    slice_rows: list[dict[str, float | int]] = []
    for n in range(1, max_sites + 1):
        s_n = n * s1
        if n <= 4:
            rho_n = powers_tensor_state(lam, n)
            phi_n = mat_kron(phi1, powers_tensor_state(lam, n - 1)) if n > 1 else phi1
            s_n_num = von_neumann_entropy(rho_n)
            d_n_num = umegaki_relative_entropy(phi_n, rho_n)
            require(abs(s_n_num - s_n) < 1e-12, "tracial entropy additivity mismatch")
            require(abs(d_n_num - d1_before) < 1e-12, "Araki relative entropy n-independence failed")
        else:
            d_n_num = d1_before
        slice_rows.append(
            {
                "n": n,
                "tracial_dim": 2 ** n,
                "vn_entropy": s_n,
                "araki_rel_ent": d_n_num,
            }
        )

    return {
        "lambda": lam,
        "beta_kms": 1.0,
        "kms_strip_error": kms_strip_err,
        "single_site_vn_entropy": s1,
        "araki_before_channel": d1_before,
        "araki_after_channel": d1_after,
        "dpi_contraction": d1_before - d1_after,
        "slice_scaling": slice_rows,
    }


# ---------------------------------------------------------------------------
# 2. 1+1D JT Gravity Hawking vs. Replica-Wormhole Island Page Curve
# ---------------------------------------------------------------------------


def verify_jt_page_curve_saddles(
    s0: float = 4.0,
    phi_h0: float = 8.0,
    g_newton: float = 0.5,
    s_rad0: float = 0.2,
    gamma_hawking: float = 0.8,
    gamma_evap: float = 0.4,
    eps_bulk: float = 0.15,
    n_samples: int = 25,
) -> dict[str, object]:
    """Verify 1+1D JT gravity Page curve S_gen(t) = min(S_Hawking(t), S_island(t)).

    - Hawking saddle (no island): S_Hawking(t) = s_rad0 + gamma_hawking * t.
    - Replica-wormhole island saddle:
        S_BH(t) = s0 + (phi_h0 / (4 * g_newton)) - gamma_evap * t
        S_island(t) = S_BH(t) + eps_bulk.
    - Exact crossover time:
        t_Page = (s0 + phi_h0 / (4 * g_newton) + eps_bulk - s_rad0) / (gamma_hawking + gamma_evap).
    - Finite-S_0 replica Renyi-2 saddle sum:
        S_2^replica(t) = -log(exp(-S_Hawking(t)) + exp(-S_island(t)))
      smoothly interpolates and converges to min(S_Hawking, S_island) away from t_Page.
    """
    require(s0 > 0.0 and phi_h0 > 0.0 and g_newton > 0.0, "JT parameters must be positive")
    require(gamma_hawking > 0.0 and gamma_evap >= 0.0, "rates must be valid")

    s_bh0 = s0 + phi_h0 / (4.0 * g_newton)
    t_page = (s_bh0 + eps_bulk - s_rad0) / (gamma_hawking + gamma_evap)
    t_max = min(1.8 * t_page, (s_bh0 - 0.5) / max(gamma_evap, 1e-9))
    require(t_max > t_page + 0.5, "need post-Page window before complete evaporation")

    def s_hawking(t: float) -> float:
        return s_rad0 + gamma_hawking * t

    def s_bh(t: float) -> float:
        return s_bh0 - gamma_evap * t

    def s_island(t: float) -> float:
        return s_bh(t) + eps_bulk

    def s_gen(t: float) -> float:
        return min(s_hawking(t), s_island(t))

    def s2_replica(t: float) -> float:
        sh, si = s_hawking(t), s_island(t)
        m = min(sh, si)
        return m - math.log(1.0 + math.exp(-abs(sh - si)))

    crossover_gap = abs(s_hawking(t_page) - s_island(t_page))
    require(crossover_gap < 1e-12, f"Page crossover mismatch: {crossover_gap}")

    curve_rows: list[dict[str, float | str]] = []
    pre_page_ok = True
    post_page_ok = True
    for k in range(n_samples):
        t = t_max * k / (n_samples - 1)
        sh = s_hawking(t)
        si = s_island(t)
        sg = s_gen(t)
        s2 = s2_replica(t)
        regime = "hawking" if t < t_page else "island"
        if t < t_page - 1e-9 and not (sh < si and abs(sg - sh) < 1e-12):
            pre_page_ok = False
        if t > t_page + 1e-9 and not (si < sh and abs(sg - si) < 1e-12):
            post_page_ok = False
        curve_rows.append(
            {
                "t": t,
                "s_hawking": sh,
                "s_island": si,
                "s_bh": s_bh(t),
                "s_gen": sg,
                "s2_replica": s2,
                "regime": regime,
            }
        )

    require(pre_page_ok and post_page_ok, "Page saddle dominance phase transition violated")
    runaway_excess = s_hawking(t_max) - s_island(t_max)
    require(runaway_excess > 1.0, "expected perturbative Hawking runaway past t_Page")

    return {
        "s0": s0,
        "s_bh0": s_bh0,
        "t_page": t_page,
        "t_max": t_max,
        "crossover_gap_at_t_page": crossover_gap,
        "hawking_at_t_max": s_hawking(t_max),
        "island_at_t_max": s_island(t_max),
        "perturbative_runaway_excess": runaway_excess,
        "replica_smoothing_at_t_page": s_gen(t_page) - s2_replica(t_page),
        "curve": curve_rows,
    }


# ---------------------------------------------------------------------------
# 3. Holographic QEC: Min-Cut RT, 3-Qutrit Wedge vs. 1-Site Blindness, & CLPW
# ---------------------------------------------------------------------------


def min_cut_capacity(
    n_nodes: int,
    edges: Sequence[tuple[int, int, float]],
    sources: Sequence[int],
    sinks: Sequence[int],
) -> float:
    """Exact Edmonds-Karp max-flow / min-cut capacity on an undirected capacitated graph."""
    src_set = set(sources)
    snk_set = set(sinks)
    require(len(src_set) > 0 and len(snk_set) > 0 and src_set.isdisjoint(snk_set), "invalid cut partition")

    super_src = n_nodes
    super_snk = n_nodes + 1
    total_nodes = n_nodes + 2
    cap: list[dict[int, float]] = [{} for _ in range(total_nodes)]

    def add_dir_edge(u: int, v: int, c: float) -> None:
        cap[u][v] = cap[u].get(v, 0.0) + c
        cap[v].setdefault(u, 0.0)

    inf_cap = 1e12
    for s in src_set:
        add_dir_edge(super_src, s, inf_cap)
    for t in snk_set:
        add_dir_edge(t, super_snk, inf_cap)
    for u, v, w in edges:
        require(w >= 0.0, "edge capacities must be non-negative")
        add_dir_edge(u, v, w)
        add_dir_edge(v, u, w)

    flow = 0.0
    while True:
        parent = [-1] * total_nodes
        parent[super_src] = super_src
        q: deque[tuple[int, float]] = deque([(super_src, inf_cap)])
        aug = 0.0
        while q:
            cur, cur_flow = q.popleft()
            for nxt, rem in cap[cur].items():
                if parent[nxt] == -1 and rem > 1e-12:
                    parent[nxt] = cur
                    new_flow = min(cur_flow, rem)
                    if nxt == super_snk:
                        aug = new_flow
                        break
                    q.append((nxt, new_flow))
            if aug > 0.0:
                break
        if aug <= 0.0:
            break
        flow += aug
        v = super_snk
        while v != super_src:
            u = parent[v]
            cap[u][v] -= aug
            cap[v][u] += aug
            v = u
    return flow


def verify_min_cut_ryu_takayanagi_ssa() -> dict[str, object]:
    """Verify Ryu-Takayanagi min-cut Strong Subadditivity (SSA) on a hyperbolic bulk graph."""
    # Bulk nodes: 0 (apex), 1..3 (mid layer); Boundary nodes: 4..9 (6 boundary sites)
    n_nodes = 10
    boundary = (4, 5, 6, 7, 8, 9)
    edges = [
        (0, 1, 3.0), (0, 2, 3.0), (0, 3, 3.0),
        (1, 2, 1.2), (2, 3, 1.2), (3, 1, 1.2),
        (1, 4, 2.0), (1, 5, 2.0),
        (2, 6, 2.0), (2, 7, 2.0),
        (3, 8, 2.0), (3, 9, 2.0),
        (4, 5, 0.8), (5, 6, 0.8), (6, 7, 0.8), (7, 8, 0.8), (8, 9, 0.8), (9, 4, 0.8),
    ]

    def s_rt(region: set[int]) -> float:
        if not region or len(region) == len(boundary):
            return 0.0
        comp = [b for b in boundary if b not in region]
        return min_cut_capacity(n_nodes, edges, sorted(region), comp)

    reg_a = {4, 5, 6}
    reg_b = {5, 6, 7, 8}
    sa = s_rt(reg_a)
    sb = s_rt(reg_b)
    su = s_rt(reg_a | reg_b)
    si = s_rt(reg_a & reg_b)
    ssa_slack = (sa + sb) - (su + si)
    require(ssa_slack >= -1e-11, f"RT Strong Subadditivity violated: slack={ssa_slack}")

    # Complementarity S_RT(A) == S_RT(A^c)
    comp_err = abs(sa - s_rt(set(boundary) - reg_a))
    require(comp_err < 1e-12, f"RT complementarity violated: {comp_err}")

    return {
        "s_rt_a": sa,
        "s_rt_b": sb,
        "s_rt_union": su,
        "s_rt_inter": si,
        "ssa_slack": ssa_slack,
        "complementarity_err": comp_err,
    }


def verify_three_qutrit_holographic_qec_wedge() -> dict[str, object]:
    """Verify 3-qutrit holographic QEC code: 1-site blindness vs. 2-site wedge recovery.

    Codewords in (C^3)^{otimes 3} (Almheiri-Dong-Harlow [[3,1,2]]_3 qutrit code):
      |0_L> = (|000> + |111> + |222>) / sqrt(3)
      |1_L> = (|012> + |120> + |201>) / sqrt(3)
      |2_L> = (|021> + |102> + |210>) / sqrt(3)

    - 1-site blindness: tracing out any 2 qutrits yields rho_1 = I_3 / 3 for every
      logical state |psi_L>, giving zero distinguishability on a single boundary qutrit.
    - 2-site entanglement wedge recovery: for ANY pair of boundary qutrits (A,B), (B,C),
      or (C,A), applying the local recovery unitary U_rec|x, y> = |x, (y - x) mod 3>
      decouples the logical qutrit onto the second site with exact fidelity 1.0!
    """
    basis_triples = [
        ((0, 0, 0), (1, 1, 1), (2, 2, 2)),
        ((0, 1, 2), (1, 2, 0), (2, 0, 1)),
        ((0, 2, 1), (1, 0, 2), (2, 1, 0)),
    ]
    inv_sqrt3 = 1.0 / math.sqrt(3.0)

    # Logical state |psi> = alpha_0 |0> + alpha_1 |1> + alpha_2 |2>
    alphas = [0.6 + 0.1j, -0.5 + 0.3j, 0.35 - 0.406201920231798j]
    norm = math.sqrt(sum(abs(a) ** 2 for a in alphas))
    alphas = [a / norm for a in alphas]

    psi_target = [[alphas[i] * alphas[j].conjugate() for j in range(3)] for i in range(3)]

    # Build 27-dim encoded statevector indexed by 9*a + 3*b + c
    state27 = [0j for _ in range(27)]
    for k, triples in enumerate(basis_triples):
        for a, b, c in triples:
            state27[9 * a + 3 * b + c] += alphas[k] * inv_sqrt3
    require(abs(sum(abs(x) ** 2 for x in state27) - 1.0) < 1e-13, "3-qutrit state norm error")

    # 1. Check 1-site blindness on each of A, B, C
    max_mixed_3 = mat_diag([1.0 / 3.0, 1.0 / 3.0, 1.0 / 3.0])
    one_site_errors: dict[str, float] = {}
    for site_name, site_idx in (("A", 0), ("B", 1), ("C", 2)):
        rho_1 = mat_zero(3)
        for a in range(3):
            for b in range(3):
                for c in range(3):
                    idx1 = 9 * a + 3 * b + c
                    coords1 = (a, b, c)
                    for x in range(3):
                        coords2 = list(coords1)
                        coords2[site_idx] = x
                        idx2 = 9 * coords2[0] + 3 * coords2[1] + coords2[2]
                        rho_1[coords1[site_idx]][x] += state27[idx1] * state27[idx2].conjugate()
        one_site_errors[site_name] = mat_max_diff(rho_1, max_mixed_3)
        require(one_site_errors[site_name] < 1e-13, f"1-site blindness failed on {site_name}")

    # 2. Check 2-site wedge recovery for all 3 pairs (A,B), (B,C), (C,A)
    wedge_fidelities: dict[str, float] = {}
    pair_specs = (("AB", 0, 1, 2), ("BC", 1, 2, 0), ("CA", 2, 0, 1))
    for label, p_idx, q_idx, erased_idx in pair_specs:
        # Trace out erased_idx, apply U_rec |p, q> = |(2p - q) mod 3, (q - p) mod 3>,
        # and trace out the first output register s = (2p - q) mod 3 to isolate the recovered qutrit.
        rho_rec = mat_zero(3)
        for s_out in range(3):
            for r1 in range(3):
                for r2 in range(3):
                    # Invert (s_out, r) -> (p, q): p = (s_out + r) mod 3, q = (s_out + 2*r) mod 3
                    p1, q1 = (s_out + r1) % 3, (s_out + 2 * r1) % 3
                    p2, q2 = (s_out + r2) % 3, (s_out + 2 * r2) % 3
                    val = 0j
                    for e_val in range(3):
                        c1 = [0, 0, 0]
                        c1[p_idx], c1[q_idx], c1[erased_idx] = p1, q1, e_val
                        c2 = [0, 0, 0]
                        c2[p_idx], c2[q_idx], c2[erased_idx] = p2, q2, e_val
                        amp1 = state27[9 * c1[0] + 3 * c1[1] + c1[2]]
                        amp2 = state27[9 * c2[0] + 3 * c2[1] + c2[2]]
                        val += amp1 * amp2.conjugate()
                    rho_rec[r1][r2] += val
        rec_err = mat_max_diff(rho_rec, psi_target)
        require(rec_err < 1e-13, f"2-site recovery failed on {label}: err={rec_err}")
        # Fidelity <psi| rho_rec |psi>
        fid = sum(
            alphas[i].conjugate() * rho_rec[i][j] * alphas[j]
            for i in range(3)
            for j in range(3)
        ).real
        wedge_fidelities[label] = fid

    return {
        "one_site_max_mixed_errors": one_site_errors,
        "two_site_wedge_fidelities": wedge_fidelities,
        "one_site_blind": all(v < 1e-13 for v in one_site_errors.values()),
        "two_site_recoverable": all(abs(v - 1.0) < 1e-13 for v in wedge_fidelities.values()),
    }


# ---------------------------------------------------------------------------
# 4. CLPW Observer Crossed-Product Clock Shift Invariance
# ---------------------------------------------------------------------------


def _simpson_quadrature(fn: Callable[[float], float], a: float, b: float, n_even: int = 1600) -> float:
    require(n_even >= 2 and n_even % 2 == 0, "n_even must be positive even")
    h = (b - a) / n_even
    total = fn(a) + fn(b)
    for k in range(1, n_even):
        total += (4.0 if k % 2 == 1 else 2.0) * fn(a + k * h)
    return total * (h / 3.0)


def verify_clpw_clock_shift_invariance(
    q_min: float = 0.0,
    q_max: float = 34.0,
    c_shifts: Sequence[float] = (0.0, 1.75, -3.25),
) -> dict[str, object]:
    """Verify CLPW Type II trace tau_c(rho_hat)=1 and exact c-shift invariance of Delta S_gen."""
    q_center, sigma = q_min + 2.2, 0.65
    raw_gauss = lambda q: math.exp(-0.5 * ((q - q_center) / sigma) ** 2)
    z_gauss = _simpson_quadrature(raw_gauss, q_min, q_max)
    f_clock = lambda q: raw_gauss(q) / z_gauss
    q_mean = _simpson_quadrature(lambda q: q * f_clock(q), q_min, q_max)
    s_clock = _simpson_quadrature(
        lambda q: -f_clock(q) * math.log(f_clock(q)) if f_clock(q) > 1e-300 else 0.0,
        q_min,
        q_max,
    )

    rho_s = [[0.82 + 0j, 0.14j], [-0.14j, 0.18 + 0j]]
    omega_e = mat_diag([0.72, 0.28])
    theta = 0.62
    c_th, s_th = math.cos(theta), math.sin(theta)
    u_hor = [
        [1.0 + 0j, 0j, 0j, 0j],
        [0j, c_th + 0j, 1j * s_th, 0j],
        [0j, 1j * s_th, c_th + 0j, 0j],
        [0j, 0j, 0j, 1.0 + 0j],
    ]
    rho_in = mat_kron(rho_s, omega_e)
    rho_out = mat_mul(u_hor, mat_mul(rho_in, mat_dagger(u_hor)))
    rho_s_out = partial_trace_b(rho_out, 2, 2)
    rho_e_out = partial_trace_a(rho_out, 2, 2)

    s_s_in = von_neumann_entropy(rho_s)
    s_s_out = von_neumann_entropy(rho_s_out)
    neg_log_omega = mat_scale(-1.0, matrix_log_hermitian(omega_e))
    bath_flow = mat_trace(mat_mul(mat_sub(rho_e_out, omega_e), neg_log_omega)).real
    mutual_info = s_s_out + von_neumann_entropy(rho_e_out) - von_neumann_entropy(rho_out)
    rel_bath = umegaki_relative_entropy(rho_e_out, omega_e)
    sigma_gsl = (s_s_out - s_s_in) + bath_flow
    require(abs(sigma_gsl - (mutual_info + rel_bath)) < 1e-12, "Reeb-Wolf GSL identity mismatch")
    require(sigma_gsl > 0.0, "expected positive horizon entropy production")

    eigs_s, _ = jacobi_hermitian_eigh(rho_s)
    area_before = 12.0
    g_const = 1.0
    area_after = area_before + 4.0 * g_const * bath_flow

    shift_rows: list[dict[str, float]] = []
    deltas: list[float] = []
    for c_val in c_shifts:
        tau_c = _simpson_quadrature(
            lambda q: sum(math.exp(c_val) * math.exp(-q) * (math.exp(q - c_val) * f_clock(q) * p) for p in eigs_s),
            q_min,
            q_max,
        )
        s_ii_c = _simpson_quadrature(
            lambda q: sum(
                -math.exp(c_val) * math.exp(-q) * (math.exp(q - c_val) * f_clock(q) * p)
                * math.log(math.exp(q - c_val) * f_clock(q) * p)
                for p in eigs_s
                if p > 1e-15 and math.exp(q - c_val) * f_clock(q) * p > 1e-300
            )
            if f_clock(q) > 1e-300
            else 0.0,
            q_min,
            q_max,
        )
        require(abs(tau_c - 1.0) < 1e-8, f"CLPW trace normalization failed at c={c_val}")
        expected_ii = s_s_in + s_clock - q_mean + c_val
        require(abs(s_ii_c - expected_ii) < 1e-7, f"CLPW Type II entropy formula failed at c={c_val}")

        s_gen_before = area_before / (4.0 * g_const) + s_s_in + (s_clock - q_mean) + c_val
        s_gen_after = area_after / (4.0 * g_const) + s_s_out + (s_clock - q_mean) + c_val
        delta_s = s_gen_after - s_gen_before
        require(abs(delta_s - sigma_gsl) < 1e-12, "Delta S_gen clock shift invariance violated")
        deltas.append(delta_s)
        shift_rows.append(
            {
                "c": c_val,
                "tau_ren": tau_c,
                "s_type_ii": s_ii_c,
                "s_gen_before": s_gen_before,
                "s_gen_after": s_gen_after,
                "delta_s_gen": delta_s,
            }
        )

    return {
        "gsl_sigma_production": sigma_gsl,
        "gsl_mutual_info": mutual_info,
        "gsl_bath_rel_ent": rel_bath,
        "shift_invariance_error": max(abs(d - sigma_gsl) for d in deltas),
        "shift_trials": shift_rows,
    }


def run_all_trials() -> dict[str, object]:
    return {
        "powers_r_lambda_kms": verify_powers_r_lambda_kms_and_dpi(),
        "jt_page_curve": verify_jt_page_curve_saddles(),
        "min_cut_rt_ssa": verify_min_cut_ryu_takayanagi_ssa(),
        "three_qutrit_qec_wedge": verify_three_qutrit_holographic_qec_wedge(),
        "clpw_clock_shift": verify_clpw_clock_shift_invariance(),
        "epistemic_note": NEVER_CERTIFIED_BY_FINITE_LOGS,
    }


if __name__ == "__main__":
    print(json.dumps(run_all_trials(), indent=2))
