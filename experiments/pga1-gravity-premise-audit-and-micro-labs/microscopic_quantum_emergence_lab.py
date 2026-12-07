#!/usr/bin/env python3
"""Zero-Geometry Microscopic Quantum Emergence Lab (`microscopic_quantum_emergence_lab.py`, `PGA1`).

Pure Python stdlib, `-B -O -W error`-safe, zero bare `assert`, zero literal home paths.
Uses exact Jacobi eigendecomposition on N = 5 qubit (32 x 32) microscopic spin Hamiltonians
with ZERO pre-given spacetime metric, ZERO R_kk, and ZERO delta_S = eta_S delta_A:
  - H_gapped: 1D open TFIM (h = 1.6, unique gapped ground state)
  - H_crit:   1D open critical TFIM (h = 1.0)
  - H_all2all: non-local random 2-body all-to-all chaotic spin Hamiltonian
Evaluates emergent mutual-information geometry (P_QM_1), area-law vs. volume-law
subsystem entropy (P_QM_2), modular commutator ||[K_A, K_B]||_F, and exact unitary quench
Umegaki relative-entropy curvature (P_QM_3).
"""
from __future__ import annotations

import json
import math
import random
import sys
from typing import Any

sys.dont_write_bytecode = True
NEVER_CERTIFIED_BY_FINITE_LOGS = True


def jacobi_real_sym(mat: list[list[float]], max_iter: int = 2000, tol: float = 1e-12) -> tuple[list[float], list[list[float]]]:
    """Exact Jacobi eigensolver for real symmetric matrix -> (eigenvalues, eigenvectors_cols)."""
    n = len(mat)
    a = [row[:] for row in mat]
    v = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for _ in range(max_iter * max(1, n)):
        p, q = 0, 1 if n > 1 else 0
        max_val = 0.0
        for i in range(n):
            row_i = a[i]
            for j in range(i + 1, n):
                val = abs(row_i[j])
                if val > max_val:
                    max_val = val
                    p, q = i, j
        if max_val < tol or n <= 1:
            break
        app = a[p][p]
        aqq = a[q][q]
        apq = a[p][q]
        if abs(app - aqq) < 1e-15:
            theta = 0.25 * math.pi if apq >= 0.0 else -0.25 * math.pi
        else:
            theta = 0.5 * math.atan2(2.0 * apq, aqq - app)
        c = math.cos(theta)
        s = math.sin(theta)
        for k in range(n):
            if k != p and k != q:
                akp = a[k][p]
                akq = a[k][q]
                a[k][p] = a[p][k] = c * akp - s * akq
                a[k][q] = a[q][k] = s * akp + c * akq
        a[p][p] = c * c * app - 2.0 * s * c * apq + s * s * aqq
        a[q][q] = s * s * app + 2.0 * s * c * apq + c * c * aqq
        a[p][q] = a[q][p] = 0.0
        for k in range(n):
            vkp = v[k][p]
            vkq = v[k][q]
            v[k][p] = c * vkp - s * vkq
            v[k][q] = s * vkp + c * vkq
    evals = [a[i][i] for i in range(n)]
    order = sorted(range(n), key=lambda idx: evals[idx])
    evals_sorted = [evals[i] for i in order]
    vecs_sorted = [[v[r][i] for i in order] for r in range(n)]
    return evals_sorted, vecs_sorted


def jacobi_hermitian(mat: list[list[complex]], max_iter: int = 800, tol: float = 1e-12) -> tuple[list[float], list[list[complex]]]:
    """Exact Jacobi eigensolver for small complex Hermitian matrices (handles degeneracies)."""
    n = len(mat)
    if n == 0:
        return [], []
    # Reduce n x n complex Hermitian H = A + iB to 2n x 2n real symmetric [[A, -B], [B, A]].
    # Every eigenvalue of H appears with doubled multiplicity; complexify all 2n columns
    # and select n C-orthonormal vectors via cluster-aware modified Gram-Schmidt.
    a = [[0.0] * (2 * n) for _ in range(2 * n)]
    for i in range(n):
        for j in range(n):
            re = mat[i][j].real
            im = mat[i][j].imag
            a[i][j] = re
            a[i + n][j + n] = re
            a[i][j + n] = -im
            a[i + n][j] = im
    evals2, vecs2 = jacobi_real_sym(a, max_iter=max_iter, tol=tol)
    evals: list[float] = []
    cols: list[list[complex]] = []
    for idx in range(2 * n):
        if len(cols) == n:
            break
        cand = [complex(vecs2[r][idx], vecs2[r + n][idx]) for r in range(n)]
        # Orthogonalize against already-selected vectors in the same eigenvalue cluster
        for prev_val, prev_vec in zip(evals, cols):
            if abs(evals2[idx] - prev_val) <= 1e-7:
                ov = sum(prev_vec[r].conjugate() * cand[r] for r in range(n))
                cand = [cand[r] - ov * prev_vec[r] for r in range(n)]
        norm = math.sqrt(sum(c.real * c.real + c.imag * c.imag for c in cand))
        if norm > 0.5:
            evals.append(evals2[idx])
            cols.append([c / norm for c in cand])
    if len(cols) < n:
        # Fallback pass in case a tight boundary threshold skipped a needed direction
        for idx in range(2 * n):
            if len(cols) == n:
                break
            cand = [complex(vecs2[r][idx], vecs2[r + n][idx]) for r in range(n)]
            for prev_vec in cols:
                ov = sum(prev_vec[r].conjugate() * cand[r] for r in range(n))
                cand = [cand[r] - ov * prev_vec[r] for r in range(n)]
            norm = math.sqrt(sum(c.real * c.real + c.imag * c.imag for c in cand))
            if norm > 1e-6:
                evals.append(evals2[idx])
                cols.append([c / norm for c in cand])
    vecs = [[cols[c_idx][r] for c_idx in range(n)] for r in range(n)]
    return evals, vecs


def build_tfim_hamiltonian(n_qubits: int, j_coup: float, h_field: float) -> list[list[float]]:
    """1D open-boundary TFIM: H = -J sum Z_i Z_{i+1} - h sum X_i."""
    dim = 1 << n_qubits
    ham = [[0.0] * dim for _ in range(dim)]
    for s in range(dim):
        diag = 0.0
        for i in range(n_qubits - 1):
            zi = 1.0 if ((s >> i) & 1) == 0 else -1.0
            zj = 1.0 if ((s >> (i + 1)) & 1) == 0 else -1.0
            diag -= j_coup * zi * zj
        ham[s][s] = diag
        for i in range(n_qubits):
            t = s ^ (1 << i)
            ham[s][t] -= h_field
    return ham


def build_all2all_hamiltonian(n_qubits: int, seed: int = 7) -> list[list[float]]:
    """Non-local all-to-all random 2-body spin Hamiltonian (real symmetric)."""
    rng = random.Random(seed)
    dim = 1 << n_qubits
    ham = [[0.0] * dim for _ in range(dim)]
    j_zz = {(i, j): rng.uniform(-1.2, 1.2) for i in range(n_qubits) for j in range(i + 1, n_qubits)}
    j_xx = {(i, j): rng.uniform(-1.0, 1.0) for i in range(n_qubits) for j in range(i + 1, n_qubits)}
    h_x = [rng.uniform(-0.8, 0.8) for _ in range(n_qubits)]
    for s in range(dim):
        diag = 0.0
        for (i, j), coup in j_zz.items():
            zi = 1.0 if ((s >> i) & 1) == 0 else -1.0
            zj = 1.0 if ((s >> j) & 1) == 0 else -1.0
            diag += coup * zi * zj
        ham[s][s] = diag
        for i in range(n_qubits):
            ham[s][s ^ (1 << i)] += h_x[i]
        for (i, j), coup in j_xx.items():
            ham[s][s ^ (1 << i) ^ (1 << j)] += coup
    return ham


def reduced_density_matrix(state: list[complex], n_qubits: int, keep: list[int]) -> list[list[complex]]:
    """Exact partial trace rho_A = Tr_{complement}(|psi><psi|) for ordered qubit subset `keep`."""
    k_len = len(keep)
    dim_a = 1 << k_len
    keep_set = set(keep)
    env = [q for q in range(n_qubits) if q not in keep_set]
    dim_e = 1 << len(env)
    rho = [[0.0j] * dim_a for _ in range(dim_a)]
    for e_bits in range(dim_e):
        base = 0
        for pos, q in enumerate(env):
            if (e_bits >> pos) & 1:
                base |= 1 << q
        amps = []
        for a_bits in range(dim_a):
            idx = base
            for pos, q in enumerate(keep):
                if (a_bits >> pos) & 1:
                    idx |= 1 << q
            amps.append(state[idx])
        for r in range(dim_a):
            ar = amps[r]
            for c in range(dim_a):
                rho[r][c] += ar * amps[c].conjugate()
    return rho


def vn_entropy(rho: list[list[complex]]) -> float:
    evals, _ = jacobi_hermitian(rho)
    s = 0.0
    for lam in evals:
        if lam > 1e-13:
            s -= lam * math.log(lam)
    return s


def umegaki_rel_ent(rho: list[list[complex]], sigma: list[list[complex]], eps: float = 1e-12) -> float:
    """Exact Umegaki relative entropy S(rho || sigma) = Tr(rho (log rho - log sigma))."""
    n = len(rho)
    evals_r, vecs_r = jacobi_hermitian(rho)
    evals_s, vecs_s = jacobi_hermitian(sigma)
    tr_r_log_r = 0.0
    for lam in evals_r:
        if lam > 1e-13:
            tr_r_log_r += lam * math.log(lam)
    # log_sigma = sum_j log(max(mu_j, eps)) |w_j><w_j|
    tr_r_log_s = 0.0
    for a in range(n):
        lam_a = evals_r[a]
        if lam_a <= 1e-14:
            continue
        va = [vecs_r[r][a] for r in range(n)]
        for b in range(n):
            mu_b = max(evals_s[b], eps)
            wb = [vecs_s[r][b] for r in range(n)]
            ov = sum(va[r].conjugate() * wb[r] for r in range(n))
            tr_r_log_s += lam_a * (ov.real * ov.real + ov.imag * ov.imag) * math.log(mu_b)
    return tr_r_log_r - tr_r_log_s


def mutual_info_geometry(state: list[complex], n_qubits: int) -> dict[str, Any]:
    s_single = [vn_entropy(reduced_density_matrix(state, n_qubits, [i])) for i in range(n_qubits)]
    mi = [[0.0] * n_qubits for _ in range(n_qubits)]
    max_mi = 0.0
    dists_1d: list[float] = []
    mi_vals: list[float] = []
    for i in range(n_qubits):
        for j in range(i + 1, n_qubits):
            s_ij = vn_entropy(reduced_density_matrix(state, n_qubits, [i, j]))
            val = max(0.0, s_single[i] + s_single[j] - s_ij)
            mi[i][j] = mi[j][i] = val
            if val > max_mi:
                max_mi = val
            dists_1d.append(float(j - i))
            mi_vals.append(val)

    scale = max(max_mi, 1e-12)
    d_mi = [[0.0] * n_qubits for _ in range(n_qubits)]
    for i in range(n_qubits):
        for j in range(i + 1, n_qubits):
            dist = -math.log(max(mi[i][j], 1e-12) / scale)
            d_mi[i][j] = d_mi[j][i] = dist

    triples = 0
    violations = 0
    for i in range(n_qubits):
        for j in range(n_qubits):
            for k in range(n_qubits):
                if i != j and j != k and i != k:
                    triples += 1
                    if d_mi[i][k] > d_mi[i][j] + d_mi[j][k] + 1e-9:
                        violations += 1

    mean_x = sum(dists_1d) / len(dists_1d)
    mean_y = sum(mi_vals) / len(mi_vals)
    num = sum((x - mean_x) * (y - mean_y) for x, y in zip(dists_1d, mi_vals))
    den_x = math.sqrt(sum((x - mean_x) ** 2 for x in dists_1d))
    den_y = math.sqrt(sum((y - mean_y) ** 2 for y in mi_vals))
    corr = num / (den_x * den_y) if den_x > 1e-15 and den_y > 1e-15 else 0.0

    s_1 = vn_entropy(reduced_density_matrix(state, n_qubits, [0]))
    s_2 = vn_entropy(reduced_density_matrix(state, n_qubits, [0, 1]))
    return {
        "triangle_violation_rate": violations / max(triples, 1),
        "mi_vs_1d_corr": corr,
        "s_size_1": s_1,
        "s_size_2": s_2,
        "delta_s_1_to_2": s_2 - s_1,
    }


def modular_commutator_norm(state: list[complex], n_qubits: int, reg_a: list[int], reg_b: list[int], reg_ab: list[int], eps: float = 1e-8) -> float:
    """Compute ||[K_A (x) I, K_B (x) I]||_F embedded onto A u B = {0,1,2}."""
    rho_a = reduced_density_matrix(state, n_qubits, reg_a)
    rho_b = reduced_density_matrix(state, n_qubits, reg_b)

    def log_mat(rho: list[list[complex]]) -> list[list[complex]]:
        m = len(rho)
        evals, vecs = jacobi_hermitian(rho)
        out = [[0.0j] * m for _ in range(m)]
        for k in range(m):
            lk = -math.log(max(evals[k], eps))
            for r in range(m):
                for c in range(m):
                    out[r][c] += lk * vecs[r][k] * vecs[c][k].conjugate()
        return out

    ka = log_mat(rho_a)
    kb = log_mat(rho_b)
    dim_ab = 1 << len(reg_ab)

    def embed(k_sub: list[list[complex]], sub: list[int]) -> list[list[complex]]:
        out = [[0.0j] * dim_ab for _ in range(dim_ab)]
        pos_in_ab = {q: idx for idx, q in enumerate(reg_ab)}
        other = [q for q in reg_ab if q not in sub]
        for row_ab in range(dim_ab):
            for col_ab in range(dim_ab):
                same_other = all(
                    ((row_ab >> pos_in_ab[q]) & 1) == ((col_ab >> pos_in_ab[q]) & 1)
                    for q in other
                )
                if not same_other:
                    continue
                ra = sum((((row_ab >> pos_in_ab[q]) & 1) << i) for i, q in enumerate(sub))
                ca = sum((((col_ab >> pos_in_ab[q]) & 1) << i) for i, q in enumerate(sub))
                out[row_ab][col_ab] = k_sub[ra][ca]
        return out

    ea = embed(ka, reg_a)
    eb = embed(kb, reg_b)
    frob_sq = 0.0
    for i in range(dim_ab):
        for j in range(dim_ab):
            comm = 0.0j
            for m in range(dim_ab):
                comm += ea[i][m] * eb[m][j] - eb[i][m] * ea[m][j]
            frob_sq += comm.real * comm.real + comm.imag * comm.imag
    return math.sqrt(frob_sq)


def run_quantum_emergence_experiments() -> dict[str, Any]:
    n_qubits = 5
    dim = 1 << n_qubits

    evals_gap, vecs_gap = jacobi_real_sym(build_tfim_hamiltonian(n_qubits, 1.0, 1.6))
    evals_crit, vecs_crit = jacobi_real_sym(build_tfim_hamiltonian(n_qubits, 1.0, 1.0))
    evals_all, vecs_all = jacobi_real_sym(build_all2all_hamiltonian(n_qubits, seed=7))

    psi_gap0 = [complex(vecs_gap[r][0], 0.0) for r in range(dim)]
    psi_crit0 = [complex(vecs_crit[r][0], 0.0) for r in range(dim)]
    psi_all0 = [complex(vecs_all[r][0], 0.0) for r in range(dim)]
    psi_all_mid = [complex(vecs_all[r][dim // 2], 0.0) for r in range(dim)]

    geom_gap = mutual_info_geometry(psi_gap0, n_qubits)
    geom_crit = mutual_info_geometry(psi_crit0, n_qubits)
    geom_all0 = mutual_info_geometry(psi_all0, n_qubits)
    geom_all_mid = mutual_info_geometry(psi_all_mid, n_qubits)

    mod_comm_gap = modular_commutator_norm(psi_gap0, n_qubits, [0, 1], [1, 2], [0, 1, 2])
    mod_comm_all = modular_commutator_norm(psi_all_mid, n_qubits, [0, 1], [1, 2], [0, 1, 2])

    # Exact unitary quench from local Z_0 flip on gapped ground state
    psi_init = [(-psi_gap0[s] if (s & 1) else psi_gap0[s]) for s in range(dim)]
    overlaps = [sum(vecs_gap[r][k] * psi_init[r] for r in range(dim)) for k in range(dim)]
    rho_a_eq = reduced_density_matrix(psi_gap0, n_qubits, [0, 1])

    dt = 0.25
    steps = 17
    rel_ents: list[float] = []
    for step in range(steps):
        t = step * dt
        psi_t = [0.0j] * dim
        for k in range(dim):
            phase = complex(math.cos(-evals_gap[k] * t), math.sin(-evals_gap[k] * t))
            coeff = overlaps[k] * phase
            for r in range(dim):
                psi_t[r] += coeff * vecs_gap[r][k]
        rho_a_t = reduced_density_matrix(psi_t, n_qubits, [0, 1])
        rel_ents.append(umegaki_rel_ent(rho_a_t, rho_a_eq))

    second_diffs = [
        (rel_ents[i + 1] - 2.0 * rel_ents[i] + rel_ents[i - 1]) / (dt * dt)
        for i in range(1, len(rel_ents) - 1)
    ]
    min_d2 = min(second_diffs)
    max_d2 = max(second_diffs)

    p_qm_1 = (
        geom_gap["triangle_violation_rate"] <= geom_all0["triangle_violation_rate"]
        and geom_gap["mi_vs_1d_corr"] < geom_all0["mi_vs_1d_corr"]
        and geom_gap["mi_vs_1d_corr"] < -0.5
    )
    p_qm_2 = geom_gap["delta_s_1_to_2"] < geom_all_mid["delta_s_1_to_2"]
    p_qm_3 = min_d2 >= -1e-4

    return {
        "NEVER_CERTIFIED_BY_FINITE_LOGS": NEVER_CERTIFIED_BY_FINITE_LOGS,
        "n_qubits": n_qubits,
        "ground_gap_energy": evals_gap[1] - evals_gap[0],
        "gapped_1d_ground": {**geom_gap, "modular_commutator_norm": mod_comm_gap},
        "critical_1d_ground": geom_crit,
        "all2all_ground": geom_all0,
        "all2all_mid_chaotic": {**geom_all_mid, "modular_commutator_norm": mod_comm_all},
        "unitary_quench_rel_ent": {
            "dt": dt,
            "s_rel_series": rel_ents,
            "min_discrete_second_diff": min_d2,
            "max_discrete_second_diff": max_d2,
            "negative_second_diff_count": sum(1 for v in second_diffs if v < -1e-4),
        },
        "verdicts": {
            "P_QM_1": "SUPPORTED" if p_qm_1 else "DEFEATED",
            "P_QM_2": "SUPPORTED" if p_qm_2 else "DEFEATED",
            "P_QM_3": "SUPPORTED" if p_qm_3 else "DEFEATED",
        },
    }


if __name__ == "__main__":
    print(json.dumps(run_quantum_emergence_experiments(), indent=2))
