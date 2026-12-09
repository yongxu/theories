#!/usr/bin/env python3
"""PGA5 Track 1: 1+1D SU(2) & 2+1D S_3 Non-Abelian Gauge Entanglement,
Pinned XXZ Metric, UV QNEC Crossover & Colliding Spinon Shockwaves.

Pure Python 3 stdlib + runtime-compiled C99 kernel (`_nonabelian_qnec_kernel.c`).
Zero third-party numeric packages, zero bare `assert` statements, zero literal home paths.
"""
from __future__ import annotations

import argparse
import atexit
import cmath
import ctypes
import hashlib
import heapq
import itertools
import json
import math
import os
from pathlib import Path
import subprocess
import tempfile
import time
from typing import Any

NEVER_CERTIFIED_BY_FINITE_LOGS = True
INF_DIST = 1e18
TWO_LN2 = 2.0 * math.log(2.0)

HERE = Path(__file__).resolve().parent
C_SOURCE = HERE / "_nonabelian_qnec_kernel.c"
PREREG_PATH = HERE / "preregistered_predictions.json"
RESULTS_JSON_PATH = HERE / "RESULTS.json"
RESULTS_MD_PATH = HERE / "RESULTS.md"

_KERNEL_CACHE: dict[str, Any] = {}


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"PGA5 TRACK 1 FAILURE: {msg}")


def load_c_kernel() -> ctypes.CDLL:
    if "lib" in _KERNEL_CACHE:
        return _KERNEL_CACHE["lib"]
    require(C_SOURCE.is_file(), f"Missing C99 kernel source: {C_SOURCE.name}")
    tmpdir = Path(tempfile.gettempdir())
    so_path = tmpdir / f"pf4_nonabelian_qnec_{os.getpid()}.dylib"
    cmd = [
        "/usr/bin/clang",
        "-O3",
        "-std=c99",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-shared",
        "-fPIC",
        str(C_SOURCE),
        "-lm",
        "-o",
        str(so_path),
    ]
    res = subprocess.run(cmd, capture_output=True, text=True, check=False)
    if res.returncode != 0:
        raise RuntimeError(f"C99 kernel compile failed:\n{res.stderr}\n{res.stdout}")

    def _cleanup() -> None:
        if so_path.exists():
            so_path.unlink(missing_ok=True)

    atexit.register(_cleanup)
    lib = ctypes.CDLL(str(so_path))
    c_int_p = ctypes.POINTER(ctypes.c_int)
    c_dbl_p = ctypes.POINTER(ctypes.c_double)
    c_u64_p = ctypes.POINTER(ctypes.c_uint64)

    lib.real_sym_eigh_c.argtypes = [ctypes.c_int, c_dbl_p, c_dbl_p, c_dbl_p]
    lib.real_sym_eigh_c.restype = ctypes.c_int
    lib.herm_eigh_c.argtypes = [ctypes.c_int, c_dbl_p, c_dbl_p, c_dbl_p]
    lib.herm_eigh_c.restype = ctypes.c_int
    lib.run_dmrg_2site_c.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        c_int_p, c_dbl_p, c_int_p, c_int_p, c_dbl_p, c_dbl_p,
    ]
    lib.run_dmrg_2site_c.restype = ctypes.c_double
    lib.mps_apply_mpo_c.argtypes = [
        ctypes.c_int, ctypes.c_int, c_int_p, c_dbl_p,
        c_int_p, c_dbl_p, c_int_p, c_dbl_p, c_dbl_p,
    ]
    lib.mps_apply_mpo_c.restype = ctypes.c_int
    lib.mps_measure_bonds_and_triples_c.argtypes = [
        ctypes.c_int, ctypes.c_int, c_int_p, c_dbl_p,
        ctypes.c_int, c_dbl_p, ctypes.c_int, c_dbl_p, c_dbl_p, c_dbl_p,
    ]
    lib.mps_measure_bonds_and_triples_c.restype = None
    lib.run_tebd2_c.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int,
        c_int_p, c_dbl_p, c_dbl_p, c_dbl_p,
        ctypes.c_int, c_int_p, c_dbl_p, c_dbl_p,
        c_dbl_p, c_dbl_p, c_dbl_p, c_int_p, c_dbl_p, c_dbl_p,
    ]
    lib.run_tebd2_c.restype = ctypes.c_int
    lib.mps_all_pairs_mi_c.argtypes = [
        ctypes.c_int, ctypes.c_int, c_int_p, c_dbl_p, c_dbl_p, c_dbl_p,
    ]
    lib.mps_all_pairs_mi_c.restype = ctypes.c_int
    lib.sparse_herm_lanczos_c.argtypes = [
        ctypes.c_int, c_int_p, c_int_p, c_dbl_p, c_dbl_p,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, c_dbl_p, c_dbl_p,
    ]
    lib.sparse_herm_lanczos_c.restype = ctypes.c_int
    lib.basis_state_1_and_2site_mi_c.argtypes = [
        ctypes.c_int, ctypes.c_int, c_u64_p, c_dbl_p, c_dbl_p, c_dbl_p,
    ]
    lib.basis_state_1_and_2site_mi_c.restype = ctypes.c_int
    lib.gram_and_sector_entropies_c.argtypes = [
        ctypes.c_int, ctypes.c_int, c_dbl_p,
        ctypes.c_int, c_int_p, c_int_p, c_dbl_p, c_dbl_p,
        c_dbl_p, c_dbl_p, c_dbl_p, c_dbl_p,
    ]
    lib.gram_and_sector_entropies_c.restype = ctypes.c_int

    _KERNEL_CACHE["lib"] = lib
    return lib


# ---------- Linear Algebra & Matrix Helpers ----------
I2 = [[1.0 + 0j, 0j], [0j, 1.0 + 0j]]
Sx = [[0j, 0.5 + 0j], [0.5 + 0j, 0j]]
Sy = [[0j, -0.5j], [0.5j, 0j]]
Sz = [[0.5 + 0j, 0j], [0j, -0.5 + 0j]]
Sp = [[0j, 1.0 + 0j], [0j, 0j]]
Sm = [[0j, 0j], [1.0 + 0j, 0j]]
X_P = [[0j, 1.0 + 0j], [1.0 + 0j, 0j]]
Y_P = [[0j, -1j], [1j, 0j]]
Z_P = [[1.0 + 0j, 0j], [0j, -1.0 + 0j]]


def scale_m(M: list[list[complex]], c: complex) -> list[list[complex]]:
    return [[c * M[r][col] for col in range(len(M[0]))] for r in range(len(M))]


def add_m(A: list[list[complex]], B: list[list[complex]]) -> list[list[complex]]:
    return [[A[r][c] + B[r][c] for c in range(len(A[0]))] for r in range(len(A))]


def sub_m(A: list[list[complex]], B: list[list[complex]]) -> list[list[complex]]:
    return [[A[r][c] - B[r][c] for c in range(len(A[0]))] for r in range(len(A))]


def kron(A: list[list[complex]], B: list[list[complex]]) -> list[list[complex]]:
    ra, ca, rb, cb = len(A), len(A[0]), len(B), len(B[0])
    return [[A[i][j] * B[k][l] for j in range(ca) for l in range(cb)] for i in range(ra) for k in range(rb)]


def k3(A: list[list[complex]], B: list[list[complex]], C: list[list[complex]]) -> list[list[complex]]:
    return kron(kron(A, B), C)


def put_mpo_block(W: list[list[list[list[complex]]]], r: int, c: int, M: list[list[complex]]) -> None:
    for so in range(2):
        for si in range(2):
            W[r][c][so][si] = M[so][si]


def exph_4x4(lib: ctypes.CDLL, H4: list[list[complex]], coeff_cpx: complex) -> list[list[complex]]:
    arr = (ctypes.c_double * 32)()
    for r in range(4):
        for c in range(4):
            arr[2 * (r * 4 + c)] = H4[r][c].real
            arr[2 * (r * 4 + c) + 1] = H4[r][c].imag
    ev = (ctypes.c_double * 4)()
    vec = (ctypes.c_double * 32)()
    rc = lib.herm_eigh_c(4, arr, ev, vec)
    require(rc == 0, f"herm_eigh_c failed with {rc}")
    V = [[complex(vec[2 * (r * 4 + c)], vec[2 * (r * 4 + c) + 1]) for c in range(4)] for r in range(4)]
    U = [[0j] * 4 for _ in range(4)]
    for k in range(4):
        lam = cmath.exp(coeff_cpx * ev[k])
        for r in range(4):
            for c in range(4):
                U[r][c] += V[r][k] * lam * V[c][k].conjugate()
    return U


def c_herm_entropy(lib: ctypes.CDLL, mat: list[list[complex]]) -> float:
    n = len(mat)
    if n == 0:
        return 0.0
    if n == 1:
        return 0.0
    arr = (ctypes.c_double * (2 * n * n))()
    for r in range(n):
        for c in range(n):
            arr[2 * (r * n + c)] = mat[r][c].real
            arr[2 * (r * n + c) + 1] = mat[r][c].imag
    ev = (ctypes.c_double * n)()
    rc = lib.herm_eigh_c(n, arr, ev, None)
    require(rc == 0, f"herm_eigh_c failed with {rc}")
    pos = [v for v in ev if v > 1e-14]
    s = sum(pos)
    if s <= 1e-15:
        return 0.0
    inv_s = 1.0 / s
    return -sum((v * inv_s) * math.log(v * inv_s) for v in pos)


# ---------- (a) 1+1D SU(2) Kogut-Susskind Lattice Gauge Theory ----------
def su2_cg(j1: float, m1: float, j2: float, m2: float, J: float, M: float) -> float:
    if abs(m1 + m2 - M) > 1e-9:
        return 0.0
    if J < abs(j1 - j2) - 1e-9 or J > j1 + j2 + 1e-9:
        return 0.0
    if abs(M) > J + 1e-9 or abs(m1) > j1 + 1e-9 or abs(m2) > j2 + 1e-9:
        return 0.0

    def fact(x: float) -> int:
        return math.factorial(int(round(x)))

    t1 = (
        (2.0 * J + 1.0)
        * fact(J + j1 - j2)
        * fact(J - j1 + j2)
        * fact(j1 + j2 - J)
        / fact(j1 + j2 + J + 1)
    )
    t2 = (
        fact(J + M)
        * fact(J - M)
        * fact(j1 + m1)
        * fact(j1 - m1)
        * fact(j2 + m2)
        * fact(j2 - m2)
    )
    pref = math.sqrt(t1 * t2)
    kmin = max(0, int(round(j2 - J - m1)), int(round(j1 - J + m2)))
    kmax = min(int(round(j1 + j2 - J)), int(round(j1 - m1)), int(round(j2 + m2)))
    s = 0.0
    for k in range(kmin, kmax + 1):
        denom = (
            fact(k)
            * fact(j1 + j2 - J - k)
            * fact(j1 - m1 - k)
            * fact(j2 + m2 - k)
            * fact(J - j2 + m1 + k)
            * fact(J - j1 - m2 + k)
        )
        s += ((-1) ** k) / denom
    return pref * s


def su2_m_vals(j: float) -> list[float]:
    two_j = int(round(2.0 * j))
    return [x * 0.5 for x in range(-two_j, two_j + 1, 2)]


def _su2_f_info(bits2: int) -> tuple[int, float, float]:
    if bits2 == 0:
        return 0, 0.0, 0.0
    if bits2 == 2:
        return 1, 0.5, 0.5
    if bits2 == 1:
        return 1, 0.5, -0.5
    return 2, 0.0, 0.0


def _su2_f_hop_2site(st: int, c_idx: int, cp_idx: int) -> tuple[int, int] | None:
    m_ann = 2 + cp_idx
    m_cre = c_idx
    if not ((st >> (3 - m_ann)) & 1):
        return None
    sgn = 1
    for k in range(m_ann):
        if (st >> (3 - k)) & 1:
            sgn *= -1
    st1 = st ^ (1 << (3 - m_ann))
    if (st1 >> (3 - m_cre)) & 1:
        return None
    for k in range(m_cre):
        if (st1 >> (3 - k)) & 1:
            sgn *= -1
    return st1 | (1 << (3 - m_cre)), sgn


def build_su2_hop_table(jmax: float = 1.0) -> dict[tuple[float, float, int, float, int, int, float, int], float]:
    j_vals = [0.5 * k for k in range(int(round(2.0 * jmax)) + 1)]

    def make_red2(jL: float, mL: float, n0: int, j0: float, n1: int, jR: float, mR: float) -> dict[tuple[int, float, float, float], float]:
        res: dict[tuple[int, float, float, float], float] = {}
        for b0 in range(4):
            fn0, jm0, mm0 = _su2_f_info(b0)
            if fn0 != n0:
                continue
            for b1 in range(4):
                fn1, jm1, mm1 = _su2_f_info(b1)
                if fn1 != n1:
                    continue
                st = (b0 << 2) | b1
                for m0L in su2_m_vals(j0):
                    c0 = su2_cg(jL, mL, jm0, mm0, j0, m0L)
                    if abs(c0) < 1e-12:
                        continue
                    for m0R in su2_m_vals(j0):
                        c1 = su2_cg(j0, m0R, jm1, mm1, jR, mR)
                        if abs(c1) < 1e-12:
                            continue
                        key = (st, j0, m0L, m0R)
                        res[key] = res.get(key, 0.0) + c0 * c1
        nrm = math.sqrt(sum(v * v for v in res.values()))
        if nrm > 0.0:
            for k in res:
                res[k] /= nrm
        return res

    table: dict[tuple[float, float, int, float, int, int, float, int], float] = {}
    for jL in j_vals:
        for jR in j_vals:
            for n0 in (0, 1):
                n0p = n0 + 1
                for n1 in (1, 2):
                    n1p = n1 - 1
                    for j0 in j_vals:
                        for j0p in j_vals:
                            if abs(abs(j0p - j0) - 0.5) > 1e-9:
                                continue
                            ket = make_red2(jL, jL, n0, j0, n1, jR, jR)
                            bra = make_red2(jL, jL, n0p, j0p, n1p, jR, jR)
                            if not ket or not bra:
                                continue
                            acc = 0.0
                            for (st, j, m0L, m0R), val in ket.items():
                                for c in (0, 1):
                                    mc = 0.5 if c == 0 else -0.5
                                    for cp in (0, 1):
                                        mcp = 0.5 if cp == 0 else -0.5
                                        fh = _su2_f_hop_2site(st, c, cp)
                                        if fh is None:
                                            continue
                                        stp, sgn = fh
                                        for (stp_b, jp, m0Lp, m0Rp), bval in bra.items():
                                            if stp_b != stp or abs(jp - j0p) > 1e-9:
                                                continue
                                            u_me = (
                                                math.sqrt((2.0 * j + 1.0) / (2.0 * jp + 1.0))
                                                * su2_cg(j, m0L, 0.5, mc, jp, m0Lp)
                                                * su2_cg(j, m0R, 0.5, mcp, jp, m0Rp)
                                            )
                                            acc += bval * val * sgn * u_me
                            if abs(acc) > 1e-12:
                                table[(jL, jR, n0, j0, n1, n0p, j0p, n1p)] = acc
    return table


def su2_gen_reduced_basis(L: int, jmax: float = 1.0) -> list[tuple[Any, ...]]:
    cur: list[tuple[tuple[Any, ...], float, int]] = [((), 0.0, 0)]
    for site in range(L):
        nxt: list[tuple[tuple[Any, ...], float, int]] = []
        for tup, jl, nf in cur:
            for n in (0, 1, 2):
                if nf + n > L or nf + n + 2 * (L - 1 - site) < L:
                    continue
                jm = 0.5 if n == 1 else 0.0
                if site == L - 1:
                    if (jm == 0.0 and abs(jl) < 1e-9) or (jm == 0.5 and abs(jl - 0.5) < 1e-9):
                        nxt.append((tup + (n,), 0.0, nf + n))
                else:
                    jrs = [jl] if jm == 0.0 else [j for j in (jl - 0.5, jl + 0.5) if -1e-9 <= j <= jmax + 1e-9]
                    for jr in jrs:
                        nxt.append((tup + (n, jr), jr, nf + n))
        cur = nxt
    return [t[0] for t in cur]


def su2_build_csr(
    basis: list[tuple[Any, ...]],
    L: int,
    J: float,
    m_q: float,
    g2: float,
    hop_table: dict[tuple[float, float, int, float, int, int, float, int], float],
    static_span: tuple[int, int] | None = None,
) -> tuple[list[int], list[int], list[float]]:
    bmap = {b: i for i, b in enumerate(basis)}
    N = len(basis)
    rows: list[dict[int, float]] = [{} for _ in range(N)]
    for i, st in enumerate(basis):
        diag = sum(m_q * (st[2 * s] if s % 2 == 0 else (2 - st[2 * s])) for s in range(L))
        for b in range(L - 1):
            jb = float(st[2 * b + 1])
            if static_span is not None and static_span[0] <= b < static_span[1]:
                jb = abs(jb - 0.5)
            diag += 0.5 * g2 * jb * (jb + 1.0)
        rows[i][i] = rows[i].get(i, 0.0) + diag
        for b in range(L - 1):
            jL = 0.0 if b == 0 else float(st[2 * b - 1])
            jR = 0.0 if b == L - 2 else float(st[2 * b + 3])
            n0, j0, n1 = int(st[2 * b]), float(st[2 * b + 1]), int(st[2 * b + 2])
            for (k_jL, k_jR, k_n0, k_j0, k_n1, k_n0p, k_j0p, k_n1p), val in hop_table.items():
                if (k_jL, k_jR, k_n0, k_j0, k_n1) == (jL, jR, n0, j0, n1):
                    nst = list(st)
                    nst[2 * b], nst[2 * b + 1], nst[2 * b + 2] = k_n0p, k_j0p, k_n1p
                    j = bmap[tuple(nst)]
                    hv = J * val
                    rows[i][j] = rows[i].get(j, 0.0) + hv
                    rows[j][i] = rows[j].get(i, 0.0) + hv
    rp = [0]
    ci: list[int] = []
    vr: list[float] = []
    for i in range(N):
        for j, v in sorted(rows[i].items()):
            ci.append(j)
            vr.extend([v, 0.0])
        rp.append(len(ci))
    return rp, ci, vr


def su2_unreduced_l4_crosscheck(
    lib: ctypes.CDLL,
    J: float,
    m_q: float,
    g2: float,
    hop_table: dict[tuple[float, float, int, float, int, int, float, int], float],
) -> dict[str, float]:
    L = 4
    red4 = su2_gen_reduced_basis(L, 1.0)
    N = len(red4)
    f4_states = [st for st in range(256) if st.bit_count() == 4]
    f4_by_n: dict[tuple[int, int, int, int], list[int]] = {}
    for st in f4_states:
        ns = (
            _su2_f_info((st >> 6) & 3)[0],
            _su2_f_info((st >> 4) & 3)[0],
            _su2_f_info((st >> 2) & 3)[0],
            _su2_f_info(st & 3)[0],
        )
        f4_by_n.setdefault(ns, []).append(st)

    full4: list[dict[tuple[int, tuple[float, float, float], tuple[float, float, float], tuple[float, float, float]], float]] = []
    for n0, j0, n1, j1, n2, j2, n3 in red4:
        vec: dict[Any, float] = {}
        for st in f4_by_n[(n0, n1, n2, n3)]:
            _, jm0, mm0 = _su2_f_info((st >> 6) & 3)
            _, jm1, mm1 = _su2_f_info((st >> 4) & 3)
            _, jm2, mm2 = _su2_f_info((st >> 2) & 3)
            _, jm3, mm3 = _su2_f_info(st & 3)
            for m0L in su2_m_vals(j0):
                c0 = su2_cg(0.0, 0.0, jm0, mm0, j0, m0L)
                if abs(c0) < 1e-12:
                    continue
                for m0R in su2_m_vals(j0):
                    for m1L in su2_m_vals(j1):
                        c1 = su2_cg(j0, m0R, jm1, mm1, j1, m1L)
                        if abs(c1) < 1e-12:
                            continue
                        for m1R in su2_m_vals(j1):
                            for m2L in su2_m_vals(j2):
                                c2 = su2_cg(j1, m1R, jm2, mm2, j2, m2L)
                                if abs(c2) < 1e-12:
                                    continue
                                for m2R in su2_m_vals(j2):
                                    c3 = su2_cg(j2, m2R, jm3, mm3, 0.0, 0.0)
                                    if abs(c3) < 1e-12:
                                        continue
                                    key = (st, (j0, m0L, m0R), (j1, m1L, m1R), (j2, m2L, m2R))
                                    vec[key] = vec.get(key, 0.0) + c0 * c1 * c2 * c3
        nrm = math.sqrt(sum(v * v for v in vec.values()))
        for k in vec:
            vec[k] /= nrm
        full4.append(vec)

    def f_hop4(st: int, b: int, c_idx: int, cp_idx: int) -> tuple[int, int] | None:
        m_ann, m_cre = 2 * (b + 1) + cp_idx, 2 * b + c_idx
        if not ((st >> (7 - m_ann)) & 1):
            return None
        sgn = 1
        for k in range(m_ann):
            if (st >> (7 - k)) & 1:
                sgn *= -1
        st1 = st ^ (1 << (7 - m_ann))
        if (st1 >> (7 - m_cre)) & 1:
            return None
        for k in range(m_cre):
            if (st1 >> (7 - k)) & 1:
                sgn *= -1
        return st1 | (1 << (7 - m_cre)), sgn

    H_unred = (ctypes.c_double * (N * N))()
    for i, bi in enumerate(red4):
        diag = sum(m_q * (bi[2 * s] if s % 2 == 0 else (2 - bi[2 * s])) for s in range(L))
        diag += sum(0.5 * g2 * bi[2 * b + 1] * (bi[2 * b + 1] + 1.0) for b in range(L - 1))
        H_unred[i * N + i] = diag

    for link in (0, 1, 2):
        for i, bi in enumerate(red4):
            for j, bj in enumerate(red4):
                if bj[2 * link] + 1 != bi[2 * link] or bj[2 * link + 2] - 1 != bi[2 * link + 2]:
                    continue
                ok = all(bi[2 * k] == bj[2 * k] for k in range(4) if k not in (link, link + 1)) and all(
                    bi[2 * k + 1] == bj[2 * k + 1] for k in range(3) if k != link
                )
                if not ok:
                    continue
                exact = 0.0
                for (st, l0, l1, l2), val in full4[j].items():
                    ls = [l0, l1, l2]
                    jj, mL, mR = ls[link]
                    for c in (0, 1):
                        mc = 0.5 if c == 0 else -0.5
                        for cp in (0, 1):
                            mcp = 0.5 if cp == 0 else -0.5
                            fh = f_hop4(st, link, c, cp)
                            if fh is None:
                                continue
                            stp, sgn = fh
                            for jp in (0.0, 0.5, 1.0):
                                if abs(abs(jp - jj) - 0.5) > 1e-9:
                                    continue
                                for mLp in su2_m_vals(jp):
                                    for mRp in su2_m_vals(jp):
                                        u_me = (
                                            math.sqrt((2.0 * jj + 1.0) / (2.0 * jp + 1.0))
                                            * su2_cg(jj, mL, 0.5, mc, jp, mLp)
                                            * su2_cg(jj, mR, 0.5, mcp, jp, mRp)
                                        )
                                        if abs(u_me) < 1e-12:
                                            continue
                                        nls = list(ls)
                                        nls[link] = (jp, mLp, mRp)
                                        kbra = (stp, nls[0], nls[1], nls[2])
                                        if kbra in full4[i]:
                                            exact += full4[i][kbra] * val * sgn * u_me
                H_unred[i * N + j] += J * exact
                H_unred[j * N + i] += J * exact

    rp, ci, vr = su2_build_csr(red4, L, J, m_q, g2, hop_table)
    H_red = [[0.0] * N for _ in range(N)]
    for i in range(N):
        for p in range(rp[i], rp[i + 1]):
            H_red[i][ci[p]] = vr[2 * p]
    max_h_diff = max(abs(H_unred[i * N + j] - H_red[i][j]) for i in range(N) for j in range(N))

    ev_unred = (ctypes.c_double * N)()
    lib.real_sym_eigh_c(N, H_unred, ev_unred, None)
    ev_red = (ctypes.c_double * 2)()
    lib.sparse_herm_lanczos_c(
        N, (ctypes.c_int * len(rp))(*rp), (ctypes.c_int * len(ci))(*ci),
        (ctypes.c_double * len(vr))(*vr), None, 40, 1, 2, ev_red, None,
    )
    return {
        "max_H_matrix_diff": max_h_diff,
        "E0_diff": abs(float(ev_unred[0]) - float(ev_red[0])),
        "E1_diff": abs(float(ev_unred[1]) - float(ev_red[1])),
    }


def su2_3term_entanglement(
    lib: ctypes.CDLL,
    basis: list[tuple[Any, ...]],
    L: int,
    psi0: list[complex],
) -> dict[str, Any]:
    b_cut = L // 2 - 1
    by_j: dict[float, list[tuple[tuple[Any, ...], tuple[Any, ...], complex]]] = {}
    ext_A_map: dict[tuple[tuple[Any, ...], float, int], int] = {}
    ext_B_map: dict[tuple[float, int, tuple[Any, ...]], int] = {}

    for i, st in enumerate(basis):
        j_cut = float(st[2 * b_cut + 1])
        a_key = st[: 2 * b_cut + 1]
        b_key = st[2 * b_cut + 2 :]
        by_j.setdefault(j_cut, []).append((a_key, b_key, psi0[i]))
        dim_j = int(round(2.0 * j_cut + 1.0))
        for m in range(dim_j):
            ka = (a_key, j_cut, m)
            kb = (j_cut, m, b_key)
            if ka not in ext_A_map:
                ext_A_map[ka] = len(ext_A_map)
            if kb not in ext_B_map:
                ext_B_map[kb] = len(ext_B_map)

    # 1. Explicit extended Hilbert space partial trace S_ext(A)
    nA = len(ext_A_map)
    rhoA_ext = [[0j] * nA for _ in range(nA)]
    by_B_ext: dict[int, list[tuple[int, complex]]] = {}
    for j_cut, entries in by_j.items():
        dim_j = int(round(2.0 * j_cut + 1.0))
        inv_sq_dim = 1.0 / math.sqrt(float(dim_j))
        for a_key, b_key, amp in entries:
            if abs(amp) < 1e-16:
                continue
            for m in range(dim_j):
                ia = ext_A_map[(a_key, j_cut, m)]
                ib = ext_B_map[(j_cut, m, b_key)]
                sgn = 1.0 if (m % 2 == 0) else -1.0
                by_B_ext.setdefault(ib, []).append((ia, amp * inv_sq_dim * sgn))

    for alist in by_B_ext.values():
        for ia1, v1 in alist:
            for ia2, v2 in alist:
                rhoA_ext[ia1][ia2] += v1 * v2.conjugate()
    s_ext = c_herm_entropy(lib, rhoA_ext)

    # 2. Independent 3-term Donnelly-Wall / Soni-Trivedi decomposition
    h_center = 0.0
    s_nonabelian = 0.0
    s_distill = 0.0
    p_by_j: dict[str, float] = {}
    for j_cut, entries in sorted(by_j.items()):
        pj = sum(v.real * v.real + v.imag * v.imag for _, _, v in entries)
        p_by_j[f"{j_cut:.1f}"] = pj
        if pj > 1e-14:
            dim_j = 2.0 * j_cut + 1.0
            h_center -= pj * math.log(pj)
            s_nonabelian += pj * math.log(dim_j)
            as_ = sorted({a for a, _, _ in entries})
            bs_ = sorted({b for _, b, _ in entries})
            am = {a: k for k, a in enumerate(as_)}
            bm = {b: k for k, b in enumerate(bs_)}
            na_j, nb_j = len(as_), len(bs_)
            C = [[0j] * nb_j for _ in range(na_j)]
            inv_sq_p = 1.0 / math.sqrt(pj)
            for a, b, v in entries:
                C[am[a]][bm[b]] = v * inv_sq_p
            rho_j = [[sum(C[r][k] * C[c][k].conjugate() for k in range(nb_j)) for c in range(na_j)] for r in range(na_j)]
            s_distill += pj * c_herm_entropy(lib, rho_j)

    rhs = h_center + s_nonabelian + s_distill
    return {
        "ext_dim_A": nA,
        "S_ext": s_ext,
        "H_center": h_center,
        "S_nonAbelian": s_nonabelian,
        "S_distill": s_distill,
        "split_residual": abs(s_ext - rhs),
        "p_by_j": p_by_j,
    }


def su2_solve_single(
    lib: ctypes.CDLL,
    L: int,
    J: float,
    m_q: float,
    g2: float,
    hop_table: dict[tuple[float, float, int, float, int, int, float, int], float],
    static_span: tuple[int, int] | None = None,
    do_entanglement: bool = True,
) -> dict[str, Any]:
    basis = su2_gen_reduced_basis(L, 1.0)
    N = len(basis)
    rp, ci, vr = su2_build_csr(basis, L, J, m_q, g2, hop_table, static_span=static_span)
    n_eigs = 2 if static_span is None else 1
    ev = (ctypes.c_double * n_eigs)()
    vecs = (ctypes.c_double * (2 * n_eigs * N))()
    rc = lib.sparse_herm_lanczos_c(
        N, (ctypes.c_int * len(rp))(*rp), (ctypes.c_int * len(ci))(*ci),
        (ctypes.c_double * len(vr))(*vr), None, 70, 2, n_eigs, ev, vecs,
    )
    require(rc == 0, f"SU(2) Lanczos failed at L={L}, g2={g2}")
    psi0 = [complex(vecs[2 * i], vecs[2 * i + 1]) for i in range(N)]
    avg_e2 = sum(
        (psi0[i].real ** 2 + psi0[i].imag ** 2)
        * sum(float(basis[i][2 * b + 1]) * (float(basis[i][2 * b + 1]) + 1.0) for b in range(L - 1))
        for i in range(N)
    ) / float(L - 1)
    out: dict[str, Any] = {
        "L": L,
        "basis_dim": N,
        "m_q": m_q,
        "g2_over_J": g2 / J,
        "E0": float(ev[0]),
        "avg_E2": avg_e2,
    }
    if n_eigs == 2:
        out["E1"] = float(ev[1])
        out["gap"] = float(ev[1] - ev[0])
    if do_entanglement:
        out["entanglement"] = su2_3term_entanglement(lib, basis, L, psi0)
    return out


def run_su2_study(lib: ctypes.CDLL, params: dict[str, Any]) -> dict[str, Any]:
    J = float(params["su2_J"])
    m_heavy = float(params["su2_mass_heavy"])
    m_light = float(params["su2_mass_light"])
    g2_list = [float(x) for x in params["su2_couplings_g2"]]
    hop_table = build_su2_hop_table(float(params["su2_jmax"]))

    l4_check = su2_unreduced_l4_crosscheck(lib, J, m_heavy, 0.5, hop_table)

    by_L_heavy: dict[str, Any] = {}
    for L in params["su2_Ls"]:
        by_L_heavy[str(L)] = {
            f"{g2:.1f}": su2_solve_single(lib, int(L), J, m_heavy, g2, hop_table, do_entanglement=True)
            for g2 in g2_list
        }

    # Light-quark baryon screening comparison at L in {6, 8}, g^2 = 3.0
    light_comp: dict[str, Any] = {}
    for L in (6, 8):
        light_comp[str(L)] = su2_solve_single(lib, L, J, m_light, 3.0, hop_table, do_entanglement=True)

    # Static Q-Qbar string potential & string-breaking on L=8, g^2 = 1.5
    L_stat = int(params["su2_static_L"])
    g2_stat = float(params["su2_static_g2"])
    seps = [int(r) for r in params["su2_static_seps"]]
    static_pot: dict[str, Any] = {}
    for label, mq in (("heavy", m_heavy), ("light", m_light)):
        vac_e0 = su2_solve_single(lib, L_stat, J, mq, g2_stat, hop_table, do_entanglement=False)["E0"]
        pots = {}
        for r in seps:
            e_src = su2_solve_single(
                lib, L_stat, J, mq, g2_stat, hop_table, static_span=(1, 1 + r), do_entanglement=False
            )["E0"]
            pots[str(r)] = e_src - vac_e0
        static_pot[label] = {"m_q": mq, "E_vac": vac_e0, "V_by_r": pots}

    return {
        "L4_unreduced_crosscheck": l4_check,
        "by_L_heavy": by_L_heavy,
        "light_quark_g30": light_comp,
        "L8_static_qqbar": static_pot,
    }


# ---------- (b) 2+1D Non-Abelian S_3 Kitaev Quantum Double Plaquette Gauge Theory ----------
def _s3_group_tables() -> tuple[list[list[int]], list[int], list[list[list[list[float]]]]]:
    elems = [(0, 1, 2), (1, 2, 0), (2, 0, 1), (1, 0, 2), (0, 2, 1), (2, 1, 0)]
    eidx = {p: i for i, p in enumerate(elems)}
    mul_tab = [[eidx[tuple(elems[a][elems[b][i]] for i in range(3))] for b in range(6)] for a in range(6)]
    inv_tab = [0] * 6
    for a in range(6):
        for b in range(6):
            if mul_tab[a][b] == 0:
                inv_tab[a] = b

    sq3_2 = math.sqrt(3.0) / 2.0
    refls = [
        [[1.0, 0.0], [0.0, -1.0]],
        [[-0.5, sq3_2], [sq3_2, 0.5]],
        [[-0.5, -sq3_2], [-sq3_2, 0.5]],
    ]
    R2: list[list[list[float]]] = []
    for perm in itertools.permutations(refls):
        cand = [
            [[1.0, 0.0], [0.0, 1.0]],
            [[-0.5, -sq3_2], [sq3_2, -0.5]],
            [[-0.5, sq3_2], [-sq3_2, -0.5]],
            perm[0],
            perm[1],
            perm[2],
        ]
        ok = True
        for a in range(6):
            for b in range(6):
                for i in range(2):
                    for j in range(2):
                        prod = sum(cand[a][i][k] * cand[b][k][j] for k in range(2))
                        if abs(prod - cand[mul_tab[a][b]][i][j]) > 1e-12:
                            ok = False
                            break
                    if not ok:
                        break
                if not ok:
                    break
            if not ok:
                break
        if ok:
            R2 = cand
            break
    require(len(R2) == 6, "Failed to match S_3 2D irrep matrices")
    R_mats = [
        [[[1.0]] for _ in range(6)],
        [[[1.0]] if g < 3 else [[-1.0]] for g in range(6)],
        R2,
    ]
    return mul_tab, inv_tab, R_mats


def _s3_build_boundary_basis(
    lib: ctypes.CDLL, R_mats: list[list[list[list[float]]]],
) -> tuple[list[int], list[int], list[float]]:
    dims = [1, 1, 2]
    v_proj: dict[tuple[int, int, int, int], list[list[float]]] = {}
    for r1 in range(3):
        for r2 in range(3):
            for r3 in range(3):
                d1, d2, d3 = dims[r1], dims[r2], dims[r3]
                dim_loc = d1 * d2 * d3
                for rout in range(3):
                    drout = dims[rout]
                    P = [0.0] * (dim_loc * dim_loc)
                    for k in range(6):
                        w = (drout / 6.0) * R_mats[rout][k][0][0]
                        for a1 in range(d1):
                            for a2 in range(d2):
                                for a3 in range(d3):
                                    row = (a1 * d2 + a2) * d3 + a3
                                    for b1 in range(d1):
                                        v1 = R_mats[r1][k][a1][b1]
                                        if abs(v1) < 1e-14:
                                            continue
                                        for b2 in range(d2):
                                            v2 = R_mats[r2][k][a2][b2]
                                            if abs(v2) < 1e-14:
                                                continue
                                            for b3 in range(d3):
                                                col = (b1 * d2 + b2) * d3 + b3
                                                P[row * dim_loc + col] += w * v1 * v2 * R_mats[r3][k][a3][b3]
                    cP = (ctypes.c_double * (dim_loc * dim_loc))(*P)
                    ev = (ctypes.c_double * dim_loc)()
                    vec = (ctypes.c_double * (dim_loc * dim_loc))()
                    lib.real_sym_eigh_c(dim_loc, cP, ev, vec)
                    v_proj[(r1, r2, r3, rout)] = [
                        [vec[row * dim_loc + idx] for row in range(dim_loc)]
                        for idx in range(dim_loc)
                        if ev[idx] > 0.5
                    ]

    sec_k: list[int] = []
    sec_d: list[int] = []
    v_flat: list[float] = []
    for r00 in range(3):
        for r10 in range(3):
            for r01 in range(3):
                for r11 in range(3):
                    rh0, rh1 = r01, r11
                    k_cnt = 0
                    for rv0 in range(3):
                        for rv1 in range(3):
                            l00 = v_proj[(rh0, rv0, rv1, r00)]
                            l10 = v_proj[(rh1, rv0, rv1, r10)]
                            if not l00 or not l10:
                                continue
                            dh0, dh1, dv0, dv1 = dims[rh0], dims[rh1], dims[rv0], dims[rv1]
                            for u00 in l00:
                                for u10 in l10:
                                    k_cnt += 1
                                    v1296 = [0.0] * 1296
                                    for ih0 in range(dh0):
                                        wh0 = [math.sqrt(dh0 / 6.0) * R_mats[rh0][g][ih0][0] for g in range(6)]
                                        for ih1 in range(dh1):
                                            wh1 = [math.sqrt(dh1 / 6.0) * R_mats[rh1][g][ih1][0] for g in range(6)]
                                            for iv0 in range(dv0):
                                                for jv0 in range(dv0):
                                                    wv0 = [math.sqrt(dv0 / 6.0) * R_mats[rv0][g][iv0][jv0] for g in range(6)]
                                                    for iv1 in range(dv1):
                                                        for jv1 in range(dv1):
                                                            c_tot = (
                                                                u00[(ih0 * dv0 + iv0) * dv1 + jv1]
                                                                * u10[(ih1 * dv0 + jv0) * dv1 + iv1]
                                                            )
                                                            if c_tot == 0.0:
                                                                continue
                                                            wv1 = [math.sqrt(dv1 / 6.0) * R_mats[rv1][g][iv1][jv1] for g in range(6)]
                                                            for g0 in range(6):
                                                                c0 = c_tot * wh0[g0]
                                                                for g1 in range(6):
                                                                    c1 = c0 * wh1[g1]
                                                                    for g2 in range(6):
                                                                        c2 = c1 * wv0[g2]
                                                                        base = ((g0 * 6 + g1) * 6 + g2) * 6
                                                                        for g3 in range(6):
                                                                            v1296[base + g3] += c2 * wv1[g3]
                                    vnrm = math.sqrt(sum(x * x for x in v1296))
                                    if vnrm > 1e-15:
                                        inv_vnrm = 1.0 / vnrm
                                        v1296 = [x * inv_vnrm for x in v1296]
                                    v_flat.extend(v1296)
                    sec_k.append(k_cnt)
                    sec_d.append(dims[r00] * dims[r10] * dims[r01] * dims[r11])
    return sec_k, sec_d, v_flat


def run_s3_2x2_torus(lib: ctypes.CDLL, hs: list[float], Jp: float) -> dict[str, Any]:
    mul, inv, R_mats = _s3_group_tables()
    sec_k, sec_d, v_flat = _s3_build_boundary_basis(lib, R_mats)
    c_sec_k = (ctypes.c_int * len(sec_k))(*sec_k)
    c_sec_d = (ctypes.c_int * len(sec_d))(*sec_d)
    c_v_flat = (ctypes.c_double * len(v_flat))(*v_flat)
    w_pw6_list: list[float] = []
    for r, dr in ((0, 1), (1, 1), (2, 2)):
        pref = math.sqrt(dr / 6.0)
        for i in range(dr):
            for j in range(dr):
                for g in range(6):
                    w_pw6_list.append(pref * R_mats[r][g][i][j])
    c_w_pw6 = (ctypes.c_double * 36)(*w_pw6_list)

    # Build 2x2 torus conjugation orbits in tree gauge (h00=v00=v01=e)
    orbs: list[list[int]] = []
    orb_id = [-1] * (6 ** 5)
    for st in range(6 ** 5):
        if orb_id[st] != -1:
            continue
        e0, e1, e2, e3, e4 = st % 6, (st // 6) % 6, (st // 36) % 6, (st // 216) % 6, (st // 1296) % 6
        orb: set[int] = set()
        for k in range(6):
            ne0 = mul[mul[k][e0]][inv[k]]
            ne1 = mul[mul[k][e1]][inv[k]]
            ne2 = mul[mul[k][e2]][inv[k]]
            ne3 = mul[mul[k][e3]][inv[k]]
            ne4 = mul[mul[k][e4]][inv[k]]
            orb.add((((ne4 * 6 + ne3) * 6 + ne2) * 6 + ne1) * 6 + ne0)
        oid = len(orbs)
        for x in orb:
            orb_id[x] = oid
        orbs.append(sorted(orb))
    M = len(orbs)

    # Precompute plaquette diagonal and electric P_{1,e} sparse operator
    bp_sum = [0.0] * M
    elec_adj: list[dict[int, float]] = [{} for _ in range(M)]
    flat_orbs: list[int] = []
    for oi, orb in enumerate(orbs):
        t = orb[0]
        e0, e1, e2, e3, e4 = t % 6, (t // 6) % 6, (t // 36) % 6, (t // 216) % 6, (t // 1296) % 6
        n_flat_p = (
            (1.0 if e1 == 0 else 0.0)
            + (1.0 if e0 == e2 else 0.0)
            + (1.0 if mul[e1][e4] == e3 else 0.0)
            + (1.0 if mul[e2][e3] == mul[e4][e0] else 0.0)
        )
        bp_sum[oi] = n_flat_p
        if abs(n_flat_p - 4.0) < 1e-12:
            flat_orbs.append(oi)
        inv_sq_i = 1.0 / math.sqrt(float(len(orb)))
        for x in orb:
            x0, x1, x2, x3, x4 = x % 6, (x // 6) % 6, (x // 36) % 6, (x // 216) % 6, (x // 1296) % 6
            for g in range(6):
                ig = inv[g]
                cands = (
                    (g, x1, x2, x3, x4),
                    (x0, g, x2, x3, x4),
                    (x0, x1, g, x3, x4),
                    (x0, x1, x2, g, x4),
                    (x0, x1, x2, x3, g),
                    (mul[g][x0], mul[x1][ig], mul[g][x2], x3, mul[mul[g][x4]][ig]),
                    (x0, mul[g][x1], mul[x2][ig], mul[g][x3], x4),
                    (x0, mul[x1][ig], mul[g][x2], x3, mul[g][x4]),
                )
                for n0, n1, n2, n3, n4 in cands:
                    oj = orb_id[(((n4 * 6 + n3) * 6 + n2) * 6 + n1) * 6 + n0]
                    w = -(1.0 / 6.0) * inv_sq_i / math.sqrt(float(len(orbs[oj])))
                    elec_adj[oi][oj] = elec_adj[oi].get(oj, 0.0) + w

    # Precompute full 1296 x 1296 -> orbit index table for fast C_mat construction
    ab_orb = [0] * (1296 * 1296)
    for A in range(1296):
        v10 = A % 6
        t = A // 6
        v00 = t % 6
        t //= 6
        h10 = t % 6
        h00 = t // 6
        iv00 = inv[v00]
        ih00 = inv[h00]
        base = A * 1296
        for B in range(1296):
            v11 = B % 6
            tb = B // 6
            v01 = tb % 6
            tb //= 6
            h11 = tb % 6
            h01 = tb // 6
            iv01 = inv[v01]
            e0 = mul[h00][h01]
            e1 = mul[mul[v00][h10]][mul[iv01][ih00]]
            e2 = mul[mul[h00][v01]][mul[h11][iv00]]
            e3 = mul[v00][v10]
            e4 = mul[mul[h00][v01]][mul[v11][ih00]]
            ab_orb[base + B] = orb_id[(((e4 * 6 + e3) * 6 + e2) * 6 + e1) * 6 + e0]

    out: dict[str, Any] = {}
    inv_sqrt_216 = 1.0 / math.sqrt(216.0)
    orb_scales = [inv_sqrt_216 / math.sqrt(float(len(orb))) for orb in orbs]

    for hv in hs:
        rp = [0]
        ci: list[int] = []
        vr: list[float] = []
        for oi in range(M):
            row_map: dict[int, float] = {oi: -Jp * bp_sum[oi]}
            if hv != 0.0:
                for oj, w in elec_adj[oi].items():
                    row_map[oj] = row_map.get(oj, 0.0) + hv * w
            for oj, val in sorted(row_map.items()):
                ci.append(oj)
                vr.extend([val, 0.0])
            rp.append(len(ci))

        n_eigs = 10 if hv == 0.0 else 4
        ev = (ctypes.c_double * n_eigs)()
        vecs = (ctypes.c_double * (2 * n_eigs * M))()
        rc = lib.sparse_herm_lanczos_c(
            M, (ctypes.c_int * len(rp))(*rp), (ctypes.c_int * len(ci))(*ci),
            (ctypes.c_double * len(vr))(*vr), None, 90, 2, n_eigs, ev, vecs,
        )
        require(rc == 0, f"S_3 2x2 torus Lanczos failed at h={hv}")

        if hv == 0.0:
            # Canonical h->0+ trivial electric-flux state: proj_flat(|R=1>^{\otimes 8})
            nrm_flat = math.sqrt(sum(float(len(orbs[oi])) for oi in flat_orbs))
            psi_orb = [0.0] * M
            for oi in flat_orbs:
                psi_orb[oi] = math.sqrt(float(len(orbs[oi]))) / nrm_flat
        else:
            psi_orb = [float(vecs[2 * i]) for i in range(M)]

        avg_bp = sum((psi_orb[i] ** 2) * bp_sum[i] for i in range(M)) / 4.0

        # Build C_mat (1296 x 1296) and compute S_ext & 3-term decomposition in C99
        weights_by_orb = [psi_orb[oi] * orb_scales[oi] for oi in range(M)]
        C_arr = (ctypes.c_double * (1296 * 1296))(*(weights_by_orb[oid] for oid in ab_orb))
        s_ext = ctypes.c_double()
        h_c = ctypes.c_double()
        s_na = ctypes.c_double()
        s_dist = ctypes.c_double()
        rc2 = lib.gram_and_sector_entropies_c(
            1296, 1296, C_arr, len(sec_k), c_sec_k, c_sec_d, c_v_flat, c_w_pw6,
            ctypes.byref(s_ext), ctypes.byref(h_c), ctypes.byref(s_na), ctypes.byref(s_dist),
        )
        require(rc2 == 0, f"S_3 gram_and_sector_entropies_c failed at h={hv}")

        entry: dict[str, Any] = {
            "h": hv,
            "physical_dim": M,
            "E0": float(ev[0]),
            "E1_minus_E0": float(ev[1] - ev[0]),
            "avg_Bp": avg_bp,
            "S_ext": float(s_ext.value),
            "H_center": float(h_c.value),
            "S_nonAbelian": float(s_na.value),
            "S_distill": float(s_dist.value),
            "split_residual": abs(float(s_ext.value) - (float(h_c.value) + float(s_na.value) + float(s_dist.value))),
        }
        if hv == 0.0:
            entry["E7_minus_E0"] = float(ev[7] - ev[0])
            entry["E8_minus_E0"] = float(ev[8] - ev[0])
        out[f"{hv:.1f}"] = entry
    return out


def run_z2_2x2_torus_control(lib: ctypes.CDLL, hs: list[float], Jp: float) -> dict[str, Any]:
    # Exact Abelian Z_2 2x2 torus control (V=4, E=8, F=4, dim=32, 4-fold GS, dim R=1 -> S_nonAbelian == 0)
    def eh(r: int, c: int) -> int:
        return (r % 2) * 2 + (c % 2)

    def ev(r: int, c: int) -> int:
        return 4 + (r % 2) * 2 + (c % 2)

    v_stars = [
        [eh(r, c), eh(r, (c - 1) % 2), ev(r, c), ev((r - 1) % 2, c)]
        for r in range(2) for c in range(2)
    ]
    plaqs = []
    for r in range(2):
        for c in range(2):
            m = 0
            for e in (eh(r, c), ev(r, (c + 1) % 2), eh((r + 1) % 2, c), ev(r, c)):
                m |= 1 << (7 - e)
            plaqs.append(m)

    loop_basis = []
    loop_map = {}
    for st in range(256):
        if all(sum((st >> (7 - e)) & 1 for e in inc) % 2 == 0 for inc in v_stars):
            loop_map[st] = len(loop_basis)
            loop_basis.append(st)
    N = len(loop_basis)

    A_links = [eh(0, 0), eh(1, 0), ev(0, 0), ev(1, 0)]
    maskA = 0
    for e in A_links:
        maskA |= 1 << (7 - e)
    wx_cut = (1 << (7 - eh(0, 0))) | (1 << (7 - eh(1, 0)))
    wy_cut = (1 << (7 - ev(0, 0))) | (1 << (7 - ev(0, 1)))

    out: dict[str, Any] = {}
    for hv in hs:
        H = (ctypes.c_double * (2 * N * N))()
        for idx, st in enumerate(loop_basis):
            # P_{1,e} for Z_2 is (1 + Z_e)/2 = (8 - st.bit_count())!
            H[2 * (idx * N + idx)] = -hv * float(8 - st.bit_count())
            for pm in plaqs:
                jdx = loop_map[st ^ pm]
                H[2 * (idx * N + jdx)] += -Jp
        evs = (ctypes.c_double * N)()
        vecs = (ctypes.c_double * (2 * N * N))()
        lib.herm_eigh_c(N, H, evs, vecs)

        if hv == 0.0:
            w_sub = (ctypes.c_double * (2 * 16))()
            for a in range(4):
                for b in range(4):
                    acc = 0j
                    for idx, st in enumerate(loop_basis):
                        wx = 1.0 if ((st & wx_cut).bit_count() % 2 == 0) else -1.0
                        wy = 1.0 if ((st & wy_cut).bit_count() % 2 == 0) else -1.0
                        va = complex(vecs[2 * (idx * N + a)], vecs[2 * (idx * N + a) + 1])
                        vb = complex(vecs[2 * (idx * N + b)], vecs[2 * (idx * N + b) + 1])
                        acc += va.conjugate() * (-(wx + wy)) * vb
                    w_sub[2 * (a * 4 + b)] = acc.real
                    w_sub[2 * (a * 4 + b) + 1] = acc.imag
            wev = (ctypes.c_double * 4)()
            wvec = (ctypes.c_double * 32)()
            lib.herm_eigh_c(4, w_sub, wev, wvec)
            psi = [0j] * N
            for idx in range(N):
                for a in range(4):
                    va = complex(vecs[2 * (idx * N + a)], vecs[2 * (idx * N + a) + 1])
                    ca = complex(wvec[2 * (a * 4 + 0)], wvec[2 * (a * 4 + 0) + 1])
                    psi[idx] += va * ca
        else:
            psi = [complex(vecs[2 * (idx * N + 0)], vecs[2 * (idx * N + 0) + 1]) for idx in range(N)]

        # S_ext and electric-center split (dim R = 1 -> S_nonAbelian == 0.0)
        by_B: dict[int, dict[int, complex]] = {}
        A_set: set[int] = set()
        for idx, st in enumerate(loop_basis):
            stA = st & maskA
            stB = st & (~maskA)
            A_set.add(stA)
            by_B.setdefault(stB, {})[stA] = psi[idx]
        A_list = sorted(A_set)
        Am = {a: k for k, a in enumerate(A_list)}
        na = len(A_list)
        rhoA = [[0j] * na for _ in range(na)]
        for ad in by_B.values():
            for a1, v1 in ad.items():
                for a2, v2 in ad.items():
                    rhoA[Am[a1]][Am[a2]] += v1 * v2.conjugate()
        s_ext = c_herm_entropy(lib, rhoA)

        by_flux: dict[tuple[int, ...], list[tuple[int, int, complex]]] = {}
        for idx, st in enumerate(loop_basis):
            fkey = tuple(
                sum((st >> (7 - e)) & 1 for e in v_stars[v] if (maskA >> (7 - e)) & 1) % 2
                for v in range(4)
            )
            by_flux.setdefault(fkey, []).append((st & maskA, st & (~maskA), psi[idx]))
        h_c, s_dist = 0.0, 0.0
        for entries in by_flux.values():
            pf = sum(v.real ** 2 + v.imag ** 2 for _, _, v in entries)
            if pf > 1e-14:
                h_c -= pf * math.log(pf)
                inv_sq = 1.0 / math.sqrt(pf)
                subA = sorted({a for a, _, _ in entries})
                subAm = {a: k for k, a in enumerate(subA)}
                subB: dict[int, dict[int, complex]] = {}
                for a, b, val in entries:
                    subB.setdefault(b, {})[a] = val * inv_sq
                ns = len(subA)
                rsub = [[0j] * ns for _ in range(ns)]
                for ad in subB.values():
                    for a1, v1 in ad.items():
                        for a2, v2 in ad.items():
                            rsub[subAm[a1]][subAm[a2]] += v1 * v2.conjugate()
                s_dist += pf * c_herm_entropy(lib, rsub)

        out[f"{hv:.1f}"] = {
            "h": hv,
            "physical_dim": N,
            "E0": float(evs[0]),
            "E3_minus_E0": float(evs[3] - evs[0]),
            "E4_minus_E0": float(evs[4] - evs[0]),
            "S_ext": s_ext,
            "H_center": h_c,
            "S_nonAbelian": 0.0,
            "S_distill": s_dist,
            "split_residual": abs(s_ext - (h_c + s_dist)),
        }
    return out


def run_s3_study(lib: ctypes.CDLL, params: dict[str, Any]) -> dict[str, Any]:
    hs = [float(x) for x in params["s3_hs"]]
    jp = float(params["s3_Jp"])
    return {
        "s3_2x2_torus": run_s3_2x2_torus(lib, hs, jp),
        "z2_2x2_control": run_z2_2x2_torus_control(lib, hs, jp),
    }


# ---------- Common Metric & QNEC Helpers (Modules c & d) ----------
def pearson_corr(xs: list[float], ys: list[float]) -> float:
    if len(xs) < 2:
        return 0.0
    mx = sum(xs) / len(xs)
    my = sum(ys) / len(ys)
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    dx = math.sqrt(sum((x - mx) ** 2 for x in xs))
    dy = math.sqrt(sum((y - my) ** 2 for y in ys))
    if dx <= 1e-15 or dy <= 1e-15:
        return 0.0
    return num / (dx * dy)


def all_pairs_dijkstra(adj: list[list[tuple[int, float]]]) -> list[list[float]]:
    n = len(adj)
    dist = [[INF_DIST] * n for _ in range(n)]
    for src in range(n):
        d_src = dist[src]
        d_src[src] = 0.0
        pq: list[tuple[float, int]] = [(0.0, src)]
        while pq:
            du, u = heapq.heappop(pq)
            if du > d_src[u]:
                continue
            for v, w in adj[u]:
                cand = du + w
                if cand < d_src[v]:
                    d_src[v] = cand
                    heapq.heappush(pq, (cand, v))
    return dist


def floyd_warshall(weights: list[list[float]]) -> list[list[float]]:
    n = len(weights)
    dist = [row[:] for row in weights]
    for k in range(n):
        rk = dist[k]
        for i in range(n):
            ri = dist[i]
            dik = ri[k]
            if dik >= INF_DIST * 0.5:
                continue
            for j in range(n):
                cand = dik + rk[j]
                if cand < ri[j]:
                    ri[j] = cand
    return dist


def triangle_violation_rate(dist: list[list[float]], tol: float = 1e-9) -> tuple[float, int]:
    n = len(dist)
    disconnected = sum(
        1 for i in range(n) for j in range(i + 1, n) if dist[i][j] >= INF_DIST * 0.5
    )
    if disconnected > 0:
        return 1.0, disconnected
    triples = 0
    violations = 0
    for i in range(n - 2):
        ri = dist[i]
        for j in range(i + 1, n - 1):
            dij = ri[j]
            rj = dist[j]
            for k in range(j + 1, n):
                dik = ri[k]
                djk = rj[k]
                triples += 1
                m_val = max(dij, dik, djk)
                if 2.0 * m_val > dij + dik + djk + tol:
                    violations += 1
    return violations / max(triples, 1), 0


def compute_sparse_geodesic_metrics(mi_mat: list[list[float]], i_cut: float) -> dict[str, Any]:
    n = len(mi_mat)
    adj: list[list[tuple[int, float]]] = [[] for _ in range(n)]
    edges = 0
    for i in range(n):
        for j in range(i + 1, n):
            m_ij = mi_mat[i][j]
            if m_ij > i_cut:
                w = -math.log(min(1.0, m_ij / TWO_LN2))
                adj[i].append((j, w))
                adj[j].append((i, w))
                edges += 1
    total_pairs = n * (n - 1) // 2
    if edges < 0.30 * total_pairs:
        dist = all_pairs_dijkstra(adj)
    else:
        weights = [[0.0 if i == j else INF_DIST for j in range(n)] for i in range(n)]
        for i in range(n):
            for j, w in adj[i]:
                weights[i][j] = w
        dist = floyd_warshall(weights)

    viol_rate, disconnected = triangle_violation_rate(dist)
    dists_1d: list[float] = []
    log_1d: list[float] = []
    geos: list[float] = []
    for i in range(n):
        for j in range(i + 1, n):
            if dist[i][j] >= INF_DIST * 0.5:
                continue
            r = float(j - i)
            dists_1d.append(r)
            log_1d.append(math.log1p(r))
            geos.append(dist[i][j])
    mid = n // 2
    mi_d10 = mi_mat[mid][mid + 10] if mid + 10 < n else 0.0
    return {
        "n_sites": n,
        "i_cut": i_cut,
        "surviving_edges": edges,
        "disconnected_pairs": disconnected,
        "triangle_violation_rate": viol_rate,
        "corr_1d": pearson_corr(geos, dists_1d),
        "corr_log1d": pearson_corr(geos, log_1d),
        "mi_mid_d10": mi_d10,
        "mi_mid_d1": mi_mat[mid][mid + 1] if mid + 1 < n else 0.0,
    }


def bethe_spinon_velocity(delta: float) -> float:
    if abs(delta) < 1e-12:
        return 1.0
    if abs(delta - 1.0) < 1e-12:
        return 0.5 * math.pi
    if delta < 1.0:
        return math.pi * math.sqrt(1.0 - delta * delta) / (2.0 * math.acos(delta))
    return math.pi * math.sqrt(delta * delta - 1.0) / (2.0 * math.acosh(delta))


def build_xxz_mpo(L: int, delta: float, h_stag: float = 0.0) -> tuple[list[int], list[float]]:
    dw = [1] + [5] * (L - 1) + [1]
    flat: list[float] = []
    sm_half = scale_m(Sm, 0.5)
    sp_half = scale_m(Sp, 0.5)
    sz_d = scale_m(Sz, delta)
    for i in range(L):
        rl, cl = dw[i], dw[i + 1]
        W = [[[[0j, 0j], [0j, 0j]] for _ in range(cl)] for _ in range(rl)]
        sgn = -1.0 if (i % 2 == 0) else 1.0
        loc = scale_m(Sz, h_stag * sgn)
        if i == 0:
            put_mpo_block(W, 0, 0, I2)
            put_mpo_block(W, 0, 1, Sp)
            put_mpo_block(W, 0, 2, Sm)
            put_mpo_block(W, 0, 3, Sz)
            if h_stag != 0.0:
                put_mpo_block(W, 0, 4, loc)
        elif i == L - 1:
            if h_stag != 0.0:
                put_mpo_block(W, 0, 0, loc)
            put_mpo_block(W, 1, 0, sm_half)
            put_mpo_block(W, 2, 0, sp_half)
            put_mpo_block(W, 3, 0, sz_d)
            put_mpo_block(W, 4, 0, I2)
        else:
            put_mpo_block(W, 0, 0, I2)
            put_mpo_block(W, 0, 1, Sp)
            put_mpo_block(W, 0, 2, Sm)
            put_mpo_block(W, 0, 3, Sz)
            if h_stag != 0.0:
                put_mpo_block(W, 0, 4, loc)
            put_mpo_block(W, 1, 4, sm_half)
            put_mpo_block(W, 2, 4, sp_half)
            put_mpo_block(W, 3, 4, sz_d)
            put_mpo_block(W, 4, 4, I2)
        for r in range(rl):
            for c in range(cl):
                for so in range(2):
                    for si in range(2):
                        flat.extend([W[r][c][so][si].real, W[r][c][so][si].imag])
    return dw, flat


def build_mfi_mpo(L: int, hx: float, hz: float) -> tuple[list[int], list[float]]:
    dw = [1] + [3] * (L - 1) + [1]
    flat: list[float] = []
    loc = add_m(scale_m(X_P, hx), scale_m(Z_P, hz))
    for i in range(L):
        rl, cl = dw[i], dw[i + 1]
        W = [[[[0j, 0j], [0j, 0j]] for _ in range(cl)] for _ in range(rl)]
        if i == 0:
            put_mpo_block(W, 0, 0, I2)
            put_mpo_block(W, 0, 1, Z_P)
            put_mpo_block(W, 0, 2, loc)
        elif i == L - 1:
            put_mpo_block(W, 0, 0, loc)
            put_mpo_block(W, 1, 0, Z_P)
            put_mpo_block(W, 2, 0, I2)
        else:
            put_mpo_block(W, 0, 0, I2)
            put_mpo_block(W, 0, 1, Z_P)
            put_mpo_block(W, 0, 2, loc)
            put_mpo_block(W, 1, 2, Z_P)
            put_mpo_block(W, 2, 2, I2)
        for r in range(rl):
            for c in range(cl):
                for so in range(2):
                    for si in range(2):
                        flat.extend([W[r][c][so][si].real, W[r][c][so][si].imag])
    return dw, flat


def build_wavepacket_mpo(
    L: int, op_site: list[list[complex]], x0: float, sigma: float, k0: float,
) -> tuple[list[int], list[float]]:
    dw = [1] + [2] * (L - 1) + [1]
    flat: list[float] = []
    for j in range(L):
        w = math.exp(-0.5 * ((j - x0) / sigma) ** 2) * cmath.exp(1j * k0 * j)
        w_op = scale_m(op_site, w)
        rl, cl = dw[j], dw[j + 1]
        W = [[[[0j, 0j], [0j, 0j]] for _ in range(cl)] for _ in range(rl)]
        if j == 0:
            put_mpo_block(W, 0, 0, I2)
            put_mpo_block(W, 0, 1, w_op)
        elif j == L - 1:
            put_mpo_block(W, 0, 0, w_op)
            put_mpo_block(W, 1, 0, I2)
        else:
            put_mpo_block(W, 0, 0, I2)
            put_mpo_block(W, 0, 1, w_op)
            put_mpo_block(W, 1, 1, I2)
        for r in range(rl):
            for c in range(cl):
                for so in range(2):
                    for si in range(2):
                        flat.extend([W[r][c][so][si].real, W[r][c][so][si].imag])
    return dw, flat


def run_mps_dmrg_and_mi(
    lib: ctypes.CDLL, L: int, chi: int, sweeps: int, dw: list[int], flat: list[float], init_spins: list[int],
    compute_mi: bool = True,
) -> tuple[float, Any, Any, list[float], list[list[float]] | None]:
    dims = (ctypes.c_int * (L + 1))()
    mps = (ctypes.c_double * (L * chi * 2 * chi * 2 * 2))()
    ent = (ctypes.c_double * (L - 1))()
    e0 = lib.run_dmrg_2site_c(
        L, chi, sweeps, 30, (ctypes.c_int * (L + 1))(*dw), (ctypes.c_double * len(flat))(*flat),
        (ctypes.c_int * L)(*init_spins), dims, mps, ent,
    )
    mi_mat: list[list[float]] | None = None
    if compute_mi:
        s1 = (ctypes.c_double * L)()
        mi_flat = (ctypes.c_double * (L * L))()
        lib.mps_all_pairs_mi_c(L, chi, dims, mps, s1, mi_flat)
        mi_mat = [[mi_flat[i * L + j] for j in range(L)] for i in range(L)]
    return float(e0), dims, mps, list(ent), mi_mat


def xxz_ed_pinned(lib: ctypes.CDLL, L: int, delta: float, h_stag: float) -> tuple[float, float, list[list[float]]]:
    basis: list[int] = []
    bmap: dict[int, int] = {}
    for comb in itertools.combinations(range(L), L // 2):
        mask = 0
        for site in comb:
            mask |= 1 << (L - 1 - site)
        bmap[mask] = len(basis)
        basis.append(mask)
    N = len(basis)
    rp = [0]
    ci: list[int] = []
    vr: list[float] = []
    for idx, st in enumerate(basis):
        diag = 0.0
        rents: dict[int, float] = {}
        for j in range(L):
            sj = (st >> (L - 1 - j)) & 1
            sz_j = 0.5 if sj == 0 else -0.5
            sgn = -1.0 if (j % 2 == 0) else 1.0
            diag += h_stag * sgn * sz_j
        for b in range(L - 1):
            s1 = (st >> (L - 1 - b)) & 1
            s2 = (st >> (L - 2 - b)) & 1
            diag += delta * (0.25 if s1 == s2 else -0.25)
            if s1 != s2:
                jdx = bmap[st ^ (1 << (L - 1 - b)) ^ (1 << (L - 2 - b))]
                rents[jdx] = rents.get(jdx, 0.0) + 0.5
        rents[idx] = diag
        for jdx, v in sorted(rents.items()):
            ci.append(jdx)
            vr.extend([v, 0.0])
        rp.append(len(ci))
    ev = (ctypes.c_double * 1)()
    vec = (ctypes.c_double * (2 * N))()
    lib.sparse_herm_lanczos_c(
        N, (ctypes.c_int * len(rp))(*rp), (ctypes.c_int * len(ci))(*ci),
        (ctypes.c_double * len(vr))(*vr), None, 60, 2, 1, ev, vec,
    )
    half = L // 2
    dim_sub = 1 << half
    Cmat = [[0j] * dim_sub for _ in range(dim_sub)]
    low_mask = dim_sub - 1
    for r, st in enumerate(basis):
        Cmat[st >> half][st & low_mask] = complex(vec[2 * r], vec[2 * r + 1])
    rho = (ctypes.c_double * (2 * dim_sub * dim_sub))()
    for a in range(dim_sub):
        for b in range(dim_sub):
            acc = sum(Cmat[a][c] * Cmat[b][c].conjugate() for c in range(dim_sub))
            rho[2 * (a * dim_sub + b)] = acc.real
            rho[2 * (a * dim_sub + b) + 1] = acc.imag
    revals = (ctypes.c_double * dim_sub)()
    lib.herm_eigh_c(dim_sub, rho, revals, None)
    s_mid = -sum(v * math.log(v) for v in revals if v > 1e-15)
    c_masks = (ctypes.c_uint64 * N)(*basis)
    s1 = (ctypes.c_double * L)()
    mi_flat = (ctypes.c_double * (L * L))()
    lib.basis_state_1_and_2site_mi_c(L, N, c_masks, vec, s1, mi_flat)
    mi_mat = [[mi_flat[i * L + j] for j in range(L)] for i in range(L)]
    return float(ev[0]), float(s_mid), mi_mat


# ---------- (c) Resolving PF3 P_MB_XXZ_METRIC (Delta=2.0, L=32) ----------
def run_pinned_xxz_metric_study(lib: ctypes.CDLL, params: dict[str, Any]) -> dict[str, Any]:
    L_ed = int(params["pinned_xxz_ed_L"])
    delta = float(params["pinned_xxz_delta"])
    e_ed, s_ed, mi_ed = xxz_ed_pinned(lib, L_ed, delta, 1e-2)
    dw_ed, flat_ed = build_xxz_mpo(L_ed, delta, 1e-2)
    e_d, _, _, ent_d, mi_d = run_mps_dmrg_and_mi(lib, L_ed, 32, 5, dw_ed, flat_ed, [i % 2 for i in range(L_ed)])
    require(mi_d is not None, "MI missing")
    ed_check = {
        "L": L_ed,
        "h_stag": 1e-2,
        "E_ed": e_ed,
        "E_dmrg": e_d,
        "energy_diff": abs(e_ed - e_d),
        "S_mid_diff": abs(s_ed - ent_d[L_ed // 2 - 1]),
        "max_mi_diff": max(abs(mi_ed[i][j] - mi_d[i][j]) for i in range(L_ed) for j in range(L_ed)),
    }

    L = int(params["pinned_xxz_L"])
    chi = int(params["pinned_xxz_chi"])
    sweeps = int(params["pinned_xxz_dmrg_sweeps"])
    by_h_stag: dict[str, Any] = {}
    for hs in params["pinned_xxz_h_stags"]:
        h_val = float(hs)
        dw, flat = build_xxz_mpo(L, delta, h_val)
        e0, _, _, ent, mi = run_mps_dmrg_and_mi(lib, L, chi, sweeps, dw, flat, [i % 2 for i in range(L)])
        require(mi is not None, "MI missing")
        m_by_cut = {f"{ic:.0e}": compute_sparse_geodesic_metrics(mi, float(ic)) for ic in params["metric_i_cut_sweep"]}
        key = "0.0" if h_val == 0.0 else f"{h_val:.0e}"
        by_h_stag[key] = {
            "h_stag": h_val,
            "ground_energy": e0,
            "S_half": ent[L // 2 - 1],
            "metric_primary": m_by_cut[f"{params['metric_i_cut_primary']:.0e}"],
            "metric_low_cut": m_by_cut[f"{params['metric_i_cut_low']:.0e}"],
            "metric_by_cut": m_by_cut,
        }
    return {"L10_ed_crosscheck": ed_check, "L32_by_h_stag": by_h_stag}


# ---------- (d) UV QNEC Crossover & Colliding Interacting Spinon Shockwaves ----------
def fejer_sum_open(series: list[float], idx: int, h: int) -> float:
    n = len(series)
    h2 = float(h * h)
    return sum(((h - abs(d)) / h2) * series[idx + d] for d in range(-(h - 1), h) if 0 <= idx + d < n)


def eval_qnec_profile(
    dS0: list[float],
    t_pp: list[float],
    t_mm: list[float],
    h_scales: list[int],
    tol: float,
    null_ray_data: dict[int, tuple[list[float], list[float]]] | None = None,
    use_total_energy: bool = False,
) -> dict[str, Any]:
    nb = len(dS0)
    by_h: dict[str, Any] = {}
    for h in h_scales:
        res_spat: list[float] = []
        res_tmm: list[float] = []
        slacks: list[float] = []
        lo = max(h, 2)
        hi = min(nb - h, nb - 2)
        for b in range(lo, hi):
            d2 = (dS0[b + h] - 2.0 * dS0[b] + dS0[b - h]) / float(h * h)
            flux_pos = [t_pp[k] + t_mm[k] for k in range(nb)] if use_total_energy else t_pp
            rhs_pp = 2.0 * math.pi * fejer_sum_open(flux_pos, b, h)
            rhs_mm = 2.0 * math.pi * fejer_sum_open(t_mm, b, h)
            res_spat.append(d2 - rhs_pp)
            res_tmm.append(d2 - rhs_mm)
            slacks.append(rhs_pp - d2)

        entry: dict[str, Any] = {
            "h": h,
            "count": len(res_spat),
            "spatial_max_res": max(res_spat) if res_spat else 0.0,
            "spatial_min_res": min(res_spat) if res_spat else 0.0,
            "spatial_viol_count": sum(1 for r in res_spat if r > tol),
            "wrong_chirality_max_res": max(res_tmm) if res_tmm else 0.0,
            "max_non_saturation_slack": max(slacks) if slacks else 0.0,
        }
        if null_ray_data and h in null_ray_data:
            dSp, dSm = null_ray_data[h]
            du = 2 * h
            res_nr: list[float] = []
            for b in range(lo, hi):
                d2_nr = (dSp[b + h] - 2.0 * dS0[b] + dSm[b - h]) / float(du * du)
                rhs_2h = 2.0 * math.pi * fejer_sum_open(t_pp, b, du)
                res_nr.append(d2_nr - rhs_2h)
            entry["null_ray_du"] = du
            entry["null_ray_max_res"] = max(res_nr) if res_nr else 0.0
            entry["null_ray_viol_count"] = sum(1 for r in res_nr if r > tol)
        by_h[str(h)] = entry
    return by_h


def run_xxz_uv_single(
    lib: ctypes.CDLL,
    L: int,
    chi: int,
    delta: float,
    dim_gs: Any,
    mps_gs: Any,
    ent_gs: list[float],
    params: dict[str, Any],
) -> dict[str, Any]:
    h2_mat = add_m(add_m(kron(Sx, Sx), kron(Sy, Sy)), scale_m(kron(Sz, Sz), delta))
    je_mat = add_m(
        sub_m(k3(Sy, Sz, Sx), k3(Sx, Sz, Sy)),
        scale_m(sub_m(add_m(k3(Sz, Sx, Sy), k3(Sx, Sy, Sz)), add_m(k3(Sy, Sx, Sz), k3(Sz, Sy, Sx))), delta),
    )
    c_op2 = (ctypes.c_double * ((L - 1) * 32))(
        *[x for _ in range(L - 1) for r in range(4) for c in range(4) for x in (h2_mat[r][c].real, h2_mat[r][c].imag)]
    )
    c_op3 = (ctypes.c_double * ((L - 2) * 128))(
        *[x for _ in range(L - 2) for r in range(8) for c in range(8) for x in (je_mat[r][c].real, je_mat[r][c].imag)]
    )
    h_gs = (ctypes.c_double * (L - 1))()
    je_gs = (ctypes.c_double * (L - 2))()
    lib.mps_measure_bonds_and_triples_c(L, chi, dim_gs, mps_gs, 1, c_op2, 1, c_op3, h_gs, je_gs)

    v_s = bethe_spinon_velocity(delta)
    k0 = float(params["uv_xxz_k0_over_pi"]) * math.pi
    x0 = 0.5 * (L - 1)
    dt_c = float(params["uv_continuity_dt"])
    uh_c = exph_4x4(lib, h2_mat, -1j * 0.5 * dt_c)
    uf_c = exph_4x4(lib, h2_mat, -1j * dt_c)
    gh_c = (ctypes.c_double * ((L - 1) * 32))(
        *[x for _ in range(L - 1) for r in range(4) for c in range(4) for x in (uh_c[r][c].real, uh_c[r][c].imag)]
    )
    gf_c = (ctypes.c_double * ((L - 1) * 32))(
        *[x for _ in range(L - 1) for r in range(4) for c in range(4) for x in (uf_c[r][c].real, uf_c[r][c].imag)]
    )

    n_half = int(params["uv_tebd_steps"]) // 2
    n_full = 2 * n_half
    dt_nr = (2.0 / v_s) / n_full
    samp_nr = (ctypes.c_int * 2)(n_half, n_full)
    gates_nr: dict[int, tuple[Any, Any]] = {}
    for sgn in (-1, +1):
        uh = exph_4x4(lib, h2_mat, -1j * 0.5 * sgn * dt_nr)
        uf = exph_4x4(lib, h2_mat, -1j * sgn * dt_nr)
        gates_nr[sgn] = (
            (ctypes.c_double * ((L - 1) * 32))(
                *[x for _ in range(L - 1) for r in range(4) for c in range(4) for x in (uh[r][c].real, uh[r][c].imag)]
            ),
            (ctypes.c_double * ((L - 1) * 32))(
                *[x for _ in range(L - 1) for r in range(4) for c in range(4) for x in (uf[r][c].real, uf[r][c].imag)]
            ),
        )

    by_sigma: dict[str, Any] = {}
    for sig in params["uv_sigmas"]:
        sigma = float(sig)
        dw_w, flat_w = build_wavepacket_mpo(L, Sz, x0=x0, sigma=sigma, k0=k0)
        dim_wp = (ctypes.c_int * (L + 1))()
        mps_wp = (ctypes.c_double * (L * chi * 2 * chi * 2 * 2))()
        nrm_wp = ctypes.c_double()
        lib.mps_apply_mpo_c(
            L, chi, dim_gs, mps_gs, (ctypes.c_int * (L + 1))(*dw_w),
            (ctypes.c_double * len(flat_w))(*flat_w), dim_wp, mps_wp, ctypes.byref(nrm_wp),
        )
        oe_c = (ctypes.c_double * (3 * (L - 1)))()
        o2_c = (ctypes.c_double * (3 * (L - 1)))()
        o3_c = (ctypes.c_double * (3 * (L - 2)))()
        fd = (ctypes.c_int * (L + 1))()
        fm = (ctypes.c_double * (L * chi * 2 * chi * 2 * 2))()
        trunc_c = ctypes.c_double()
        lib.run_tebd2_c(
            L, chi, 2, dim_wp, mps_wp, gh_c, gf_c,
            3, (ctypes.c_int * 3)(0, 1, 2), c_op2, c_op3, oe_c, o2_c, o3_c, fd, fm, ctypes.byref(trunc_c),
        )
        dh = [(o2_c[2 * (L - 1) + b] - o2_c[b]) / (2.0 * dt_c) for b in range(L - 1)]
        rhs_je = [o3_c[1 * (L - 2) + b - 1] - o3_c[1 * (L - 2) + b] for b in range(1, L - 2)]
        cont_err = max(abs(dh[b] - rhs_je[b - 1]) for b in range(1, L - 2))

        ex_e = [o2_c[b] - h_gs[b] for b in range(L - 1)]
        je_b = [0.5 * (o3_c[max(0, b - 1)] + o3_c[min(L - 3, b)]) for b in range(L - 1)]
        t_pp = [0.5 * (ex_e[b] / v_s + je_b[b] / (v_s * v_s)) for b in range(L - 1)]
        t_mm = [0.5 * (ex_e[b] / v_s - je_b[b] / (v_s * v_s)) for b in range(L - 1)]
        dS0 = [oe_c[b] - ent_gs[b] for b in range(L - 1)]

        pts_by_dir: dict[int, dict[int, list[float]]] = {}
        for sgn in (-1, +1):
            oe_n = (ctypes.c_double * (2 * (L - 1)))()
            o2_n = (ctypes.c_double * (2 * (L - 1)))()
            o3_n = (ctypes.c_double * (2 * (L - 2)))()
            trunc_nr = ctypes.c_double()
            lib.run_tebd2_c(
                L, chi, n_full, dim_wp, mps_wp, gates_nr[sgn][0], gates_nr[sgn][1],
                2, samp_nr, None, None, oe_n, o2_n, o3_n, fd, fm, ctypes.byref(trunc_nr),
            )
            pts_by_dir[sgn] = {
                1: [oe_n[b] - ent_gs[b] for b in range(L - 1)],
                2: [oe_n[(L - 1) + b] - ent_gs[b] for b in range(L - 1)],
            }
        null_ray_data = {h_nr: (pts_by_dir[-1][h_nr], pts_by_dir[+1][h_nr]) for h_nr in (1, 2)}
        qnec = eval_qnec_profile(
            dS0, t_pp, t_mm, params["uv_qnec_h_scales"], params["qnec_tol"], null_ray_data=null_ray_data,
        )
        by_sigma[f"{sigma:.1f}"] = {
            "sigma": sigma,
            "h_over_sigma_h1": 1.0 / sigma,
            "h_over_sigma_h2": 2.0 / sigma,
            "continuity_max_err": cont_err,
            "qnec_by_h": qnec,
        }
    return by_sigma


def run_mfi_uv_study(lib: ctypes.CDLL, params: dict[str, Any]) -> dict[str, Any]:
    L = int(params["uv_mfi_L"])
    chi = int(params["uv_xxz_chi"])
    hx = float(params["uv_mfi_hx"])
    hz = float(params["uv_mfi_hz"])
    dw, flat = build_mfi_mpo(L, hx, hz)
    e0, dim_gs, mps_gs, ent_gs, _ = run_mps_dmrg_and_mi(lib, L, chi, 5, dw, flat, [0] * L, compute_mi=False)
    loc1 = add_m(scale_m(X_P, hx), scale_m(Z_P, hz))
    dt = float(params["uv_continuity_dt"])
    op2_list: list[float] = []
    gh_list: list[float] = []
    gf_list: list[float] = []
    for b in range(L - 1):
        cL = 0.5 if b > 0 else 1.0
        cR = 0.5 if b + 1 < L - 1 else 1.0
        hb = add_m(kron(Z_P, Z_P), add_m(scale_m(kron(loc1, I2), cL), scale_m(kron(I2, loc1), cR)))
        uh = exph_4x4(lib, hb, -1j * 0.5 * dt)
        uf = exph_4x4(lib, hb, -1j * dt)
        for r in range(4):
            for c in range(4):
                op2_list.extend([hb[r][c].real, hb[r][c].imag])
                gh_list.extend([uh[r][c].real, uh[r][c].imag])
                gf_list.extend([uf[r][c].real, uf[r][c].imag])
    je_mat = scale_m(sub_m(k3(Z_P, Y_P, I2), k3(I2, Y_P, Z_P)), -hx)
    c_op2 = (ctypes.c_double * len(op2_list))(*op2_list)
    c_op3 = (ctypes.c_double * ((L - 2) * 128))(
        *[x for _ in range(L - 2) for r in range(8) for c in range(8) for x in (je_mat[r][c].real, je_mat[r][c].imag)]
    )
    h_gs = (ctypes.c_double * (L - 1))()
    je_gs = (ctypes.c_double * (L - 2))()
    lib.mps_measure_bonds_and_triples_c(L, chi, dim_gs, mps_gs, 1, c_op2, 1, c_op3, h_gs, je_gs)

    v_eff = 2.0 * hx
    x0 = 0.5 * (L - 1)
    k0 = float(params["uv_mfi_k0_over_pi"]) * math.pi
    by_sigma: dict[str, Any] = {}
    for sig in params["uv_sigmas"]:
        sigma = float(sig)
        dw_w, flat_w = build_wavepacket_mpo(L, Z_P, x0=x0, sigma=sigma, k0=k0)
        dim_wp = (ctypes.c_int * (L + 1))()
        mps_wp = (ctypes.c_double * (L * chi * 2 * chi * 2 * 2))()
        nrm_wp = ctypes.c_double()
        lib.mps_apply_mpo_c(
            L, chi, dim_gs, mps_gs, (ctypes.c_int * (L + 1))(*dw_w),
            (ctypes.c_double * len(flat_w))(*flat_w), dim_wp, mps_wp, ctypes.byref(nrm_wp),
        )
        oe = (ctypes.c_double * (3 * (L - 1)))()
        o2 = (ctypes.c_double * (3 * (L - 1)))()
        o3 = (ctypes.c_double * (3 * (L - 2)))()
        fd = (ctypes.c_int * (L + 1))()
        fm = (ctypes.c_double * (L * chi * 2 * chi * 2 * 2))()
        trunc = ctypes.c_double()
        lib.run_tebd2_c(
            L, chi, 2, dim_wp, mps_wp, (ctypes.c_double * len(gh_list))(*gh_list),
            (ctypes.c_double * len(gf_list))(*gf_list), 3, (ctypes.c_int * 3)(0, 1, 2),
            c_op2, c_op3, oe, o2, o3, fd, fm, ctypes.byref(trunc),
        )
        ex_e = [o2[b] - h_gs[b] for b in range(L - 1)]
        je_b = [0.5 * (o3[max(0, b - 1)] + o3[min(L - 3, b)]) for b in range(L - 1)]
        t_pp = [0.5 * (ex_e[b] / v_eff + je_b[b] / (v_eff * v_eff)) for b in range(L - 1)]
        t_mm = [0.5 * (ex_e[b] / v_eff - je_b[b] / (v_eff * v_eff)) for b in range(L - 1)]
        dS0 = [oe[b] - ent_gs[b] for b in range(L - 1)]
        by_sigma[f"{sigma:.1f}"] = {
            "sigma": sigma,
            "ground_energy": e0,
            "qnec_by_h": eval_qnec_profile(dS0, t_pp, t_mm, params["uv_qnec_h_scales"], params["qnec_tol"]),
        }
    return {"L": L, "hx": hx, "hz": hz, "by_sigma": by_sigma}


def _linear_slope(xs: list[float], ys: list[float]) -> float:
    n = len(xs)
    if n < 2:
        return 0.0
    mx = sum(xs) / n
    my = sum(ys) / n
    den = sum((x - mx) ** 2 for x in xs)
    if den <= 1e-15:
        return 0.0
    return sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / den


def run_colliding_spinons_single(
    lib: ctypes.CDLL,
    L: int,
    chi: int,
    delta: float,
    dim_gs: Any,
    mps_gs: Any,
    ent_gs: list[float],
    params: dict[str, Any],
) -> dict[str, Any]:
    h2_mat = add_m(add_m(kron(Sx, Sx), kron(Sy, Sy)), scale_m(kron(Sz, Sz), delta))
    je_mat = add_m(
        sub_m(k3(Sy, Sz, Sx), k3(Sx, Sz, Sy)),
        scale_m(sub_m(add_m(k3(Sz, Sx, Sy), k3(Sx, Sy, Sz)), add_m(k3(Sy, Sx, Sz), k3(Sz, Sy, Sx))), delta),
    )
    c_op2 = (ctypes.c_double * ((L - 1) * 32))(
        *[x for _ in range(L - 1) for r in range(4) for c in range(4) for x in (h2_mat[r][c].real, h2_mat[r][c].imag)]
    )
    c_op3 = (ctypes.c_double * ((L - 2) * 128))(
        *[x for _ in range(L - 2) for r in range(8) for c in range(8) for x in (je_mat[r][c].real, je_mat[r][c].imag)]
    )
    h_gs = (ctypes.c_double * (L - 1))()
    je_gs = (ctypes.c_double * (L - 2))()
    lib.mps_measure_bonds_and_triples_c(L, chi, dim_gs, mps_gs, 1, c_op2, 1, c_op3, h_gs, je_gs)

    xL = float(params["coll_xL"])
    xR = float(params["coll_xR"])
    sigma = float(params["coll_sigma"])
    k0 = float(params["coll_k0_over_pi"]) * math.pi
    dw_r, flat_r = build_wavepacket_mpo(L, Sz, x0=xR, sigma=sigma, k0=-k0)
    dw_l, flat_l = build_wavepacket_mpo(L, Sz, x0=xL, sigma=sigma, k0=+k0)

    dim_1 = (ctypes.c_int * (L + 1))()
    mps_1 = (ctypes.c_double * (L * chi * 2 * chi * 2 * 2))()
    nrm_1 = ctypes.c_double()
    lib.mps_apply_mpo_c(
        L, chi, dim_gs, mps_gs, (ctypes.c_int * (L + 1))(*dw_r),
        (ctypes.c_double * len(flat_r))(*flat_r), dim_1, mps_1, ctypes.byref(nrm_1),
    )
    dim_coll = (ctypes.c_int * (L + 1))()
    mps_coll = (ctypes.c_double * (L * chi * 2 * chi * 2 * 2))()
    nrm_2 = ctypes.c_double()
    lib.mps_apply_mpo_c(
        L, chi, dim_1, mps_1, (ctypes.c_int * (L + 1))(*dw_l),
        (ctypes.c_double * len(flat_l))(*flat_l), dim_coll, mps_coll, ctypes.byref(nrm_2),
    )

    # Continuity check at t=0
    dt_c = float(params["uv_continuity_dt"])
    uh_c = exph_4x4(lib, h2_mat, -1j * 0.5 * dt_c)
    uf_c = exph_4x4(lib, h2_mat, -1j * dt_c)
    gh_c = (ctypes.c_double * ((L - 1) * 32))(
        *[x for _ in range(L - 1) for r in range(4) for c in range(4) for x in (uh_c[r][c].real, uh_c[r][c].imag)]
    )
    gf_c = (ctypes.c_double * ((L - 1) * 32))(
        *[x for _ in range(L - 1) for r in range(4) for c in range(4) for x in (uf_c[r][c].real, uf_c[r][c].imag)]
    )
    oe_c = (ctypes.c_double * (3 * (L - 1)))()
    o2_c = (ctypes.c_double * (3 * (L - 1)))()
    o3_c = (ctypes.c_double * (3 * (L - 2)))()
    fd = (ctypes.c_int * (L + 1))()
    fm = (ctypes.c_double * (L * chi * 2 * chi * 2 * 2))()
    tr_c = ctypes.c_double()
    lib.run_tebd2_c(
        L, chi, 2, dim_coll, mps_coll, gh_c, gf_c,
        3, (ctypes.c_int * 3)(0, 1, 2), c_op2, c_op3, oe_c, o2_c, o3_c, fd, fm, ctypes.byref(tr_c),
    )
    dh = [(o2_c[2 * (L - 1) + b] - o2_c[b]) / (2.0 * dt_c) for b in range(L - 1)]
    rhs_je = [o3_c[1 * (L - 2) + b - 1] - o3_c[1 * (L - 2) + b] for b in range(1, L - 2)]
    cont_err = max(abs(dh[b] - rhs_je[b - 1]) for b in range(1, L - 2))

    # Full collision TEBD2 trajectory
    v_s = bethe_spinon_velocity(delta)
    t_max = float(params["coll_tmax_vs"]) / v_s
    n_steps = int(params["coll_tebd_steps"])
    dt = t_max / float(n_steps)
    uh = exph_4x4(lib, h2_mat, -1j * 0.5 * dt)
    uf = exph_4x4(lib, h2_mat, -1j * dt)
    gh = (ctypes.c_double * ((L - 1) * 32))(
        *[x for _ in range(L - 1) for r in range(4) for c in range(4) for x in (uh[r][c].real, uh[r][c].imag)]
    )
    gf = (ctypes.c_double * ((L - 1) * 32))(
        *[x for _ in range(L - 1) for r in range(4) for c in range(4) for x in (uf[r][c].real, uf[r][c].imag)]
    )
    samp = list(range(0, n_steps + 1, 3))
    ns = len(samp)
    oe_t = (ctypes.c_double * (ns * (L - 1)))()
    o2_t = (ctypes.c_double * (ns * (L - 1)))()
    o3_t = (ctypes.c_double * (ns * (L - 2)))()
    norm_err = ctypes.c_double()
    lib.run_tebd2_c(
        L, chi, n_steps, dim_coll, mps_coll, gh, gf,
        ns, (ctypes.c_int * ns)(*samp), c_op2, c_op3, oe_t, o2_t, o3_t, fd, fm, ctypes.byref(norm_err),
    )

    nb = L - 1
    b_mid = L // 2 - 1
    dS_series: list[list[float]] = []
    max_h2_res_all = -1e9
    max_slack_all = -1e9
    for idx in range(ns):
        dSt = [oe_t[idx * nb + b] - ent_gs[b] for b in range(nb)]
        dS_series.append(dSt)
        ex_e = [o2_t[idx * nb + b] - h_gs[b] for b in range(nb)]
        je_b = [0.5 * (o3_t[idx * (L - 2) + max(0, b - 1)] + o3_t[idx * (L - 2) + min(L - 3, b)]) for b in range(nb)]
        t_pp = [0.5 * (ex_e[b] / v_s + je_b[b] / (v_s * v_s)) for b in range(nb)]
        t_mm = [0.5 * (ex_e[b] / v_s - je_b[b] / (v_s * v_s)) for b in range(nb)]
        qp = eval_qnec_profile(dSt, t_pp, t_mm, [2], params["qnec_tol"], use_total_energy=True)["2"]
        if qp["spatial_max_res"] > max_h2_res_all:
            max_h2_res_all = qp["spatial_max_res"]
        if qp["max_non_saturation_slack"] > max_slack_all:
            max_slack_all = qp["max_non_saturation_slack"]

    # Track pre-collision chiral entanglement packet center-of-mass speed v_E_front over t * v_s <= 2.05
    bL_lo = max(2, int(xL) - 8)
    bR_hi = min(nb - 2, int(xR) + 9)
    ts_fit: list[float] = []
    comL_fit: list[float] = []
    comR_fit: list[float] = []
    for idx, step in enumerate(samp):
        t_val = step * dt
        if t_val * v_s > 2.05:
            break
        dSt = dS_series[idx]
        wL = 0.0
        mL = 0.0
        for b in range(bL_lo, b_mid):
            w = max(0.0, dSt[b])
            wL += w
            mL += w * float(b)
        wR = 0.0
        mR = 0.0
        for b in range(b_mid + 1, bR_hi):
            w = max(0.0, dSt[b])
            wR += w
            mR += w * float(b)
        if wL > 1e-12 and wR > 1e-12:
            ts_fit.append(t_val)
            comL_fit.append(mL / wL)
            comR_fit.append(mR / wR)

    vL = _linear_slope(ts_fit, comL_fit)
    vR = -_linear_slope(ts_fit, comR_fit)
    v_E_front = 0.5 * (vL + vR)

    dS_mid_series = [dS_series[idx][b_mid] for idx in range(ns)]
    peak_idx = max(range(ns), key=lambda idx: dS_mid_series[idx])
    return {
        "L": L,
        "delta": delta,
        "v_s": v_s,
        "continuity_max_err": cont_err,
        "tebd_max_trunc_err": float(norm_err.value),
        "v_E_front": v_E_front,
        "v_E_over_v_s": v_E_front / v_s,
        "dS_mid_t0": dS_mid_series[0],
        "dS_mid_peak": dS_mid_series[peak_idx],
        "t_coll_peak_vs": samp[peak_idx] * dt * v_s,
        "all_time_h2_max_res": max_h2_res_all,
        "peak_interacting_slack": max_slack_all,
    }


def run_uv_and_collision_study(lib: ctypes.CDLL, params: dict[str, Any]) -> dict[str, Any]:
    L64 = int(params["uv_xxz_L"])
    chi = int(params["uv_xxz_chi"])
    sweeps = int(params["uv_xxz_dmrg_sweeps"])
    uv_by_delta: dict[str, Any] = {}
    coll_by_delta: dict[str, Any] = {}
    for d in params["uv_xxz_deltas"]:
        delta = float(d)
        dw, flat = build_xxz_mpo(L64, delta)
        e0, dim_gs, mps_gs, ent_gs, _ = run_mps_dmrg_and_mi(
            lib, L64, chi, sweeps, dw, flat, [i % 2 for i in range(L64)], compute_mi=False,
        )
        uv_res = run_xxz_uv_single(lib, L64, chi, delta, dim_gs, mps_gs, ent_gs, params)
        uv_by_delta[f"{delta:.1f}"] = {"ground_energy": e0, "v_s": bethe_spinon_velocity(delta), "by_sigma": uv_res}
        coll_by_delta[f"{delta:.1f}"] = run_colliding_spinons_single(
            lib, L64, chi, delta, dim_gs, mps_gs, ent_gs, params,
        )

    mfi_uv = run_mfi_uv_study(lib, params)
    return {
        "L64_xxz_uv_by_delta": uv_by_delta,
        "L32_mfi_uv": mfi_uv,
        "L64_colliding_spinons_by_delta": coll_by_delta,
    }


# ---------- Preregistered Scoring ----------
def evaluate_predictions(data: dict[str, Any], params: dict[str, Any]) -> dict[str, Any]:
    su2 = data["su2"]
    s3 = data["s3"]
    pin = data["pinned_xxz"]
    uvc = data["uv_and_collision"]
    tol = float(params["qnec_tol"])

    # 1. P_NA_SU2_CONFINEMENT
    l4_chk = su2["L4_unreduced_crosscheck"]
    unred_ok = l4_chk["max_H_matrix_diff"] < 1e-12 and l4_chk["E0_diff"] < 1e-12 and l4_chk["E1_diff"] < 1e-12
    heavy = su2["by_L_heavy"]
    mono_ok = all(
        heavy[str(L)]["3.0"]["gap"] > heavy[str(L)]["1.5"]["gap"] > heavy[str(L)]["0.5"]["gap"] > heavy[str(L)]["0.0"]["gap"]
        and heavy[str(L)]["3.0"]["avg_E2"] < heavy[str(L)]["0.0"]["avg_E2"]
        for L in (4, 6, 8)
    )
    light_ok = su2["light_quark_g30"]["8"]["gap"] < heavy["8"]["3.0"]["gap"]
    vh = su2["L8_static_qqbar"]["heavy"]["V_by_r"]
    vl = su2["L8_static_qqbar"]["light"]["V_by_r"]
    stat_ok = (vh["2"] > vh["1"]) and ((vl["5"] - vl["3"]) < 0.5 * (vl["2"] - vl["1"]))
    p1_ok = unred_ok and mono_ok and light_ok and stat_ok

    # 2. P_NA_SU2_ENTANGLEMENT
    ent_id_ok = all(
        heavy[str(L)][gk]["entanglement"]["split_residual"] <= 1e-14
        for L in (4, 6, 8) for gk in ("0.0", "0.5", "1.5", "3.0")
    )
    e8 = heavy["8"]
    na_pos_ok = e8["0.5"]["entanglement"]["S_nonAbelian"] > 0.02
    na_mono_ok = (
        e8["3.0"]["entanglement"]["S_nonAbelian"]
        < e8["1.5"]["entanglement"]["S_nonAbelian"]
        < e8["0.5"]["entanglement"]["S_nonAbelian"]
        < e8["0.0"]["entanglement"]["S_nonAbelian"]
    )
    p2_ok = ent_id_ok and na_pos_ok and na_mono_ok

    # 3. P_NA_S3_QUANTUM_DOUBLE
    t_s3 = s3["s3_2x2_torus"]
    t_z2 = s3["z2_2x2_control"]
    s3_topo_ok = (
        t_s3["0.0"]["E7_minus_E0"] < 1e-10
        and t_s3["0.0"]["E8_minus_E0"] > 0.9
        and t_s3["0.3"]["E1_minus_E0"] < 0.5
        and t_s3["0.3"]["avg_Bp"] > 0.70
        and t_s3["1.0"]["E1_minus_E0"] > 0.5
        and t_s3["1.0"]["avg_Bp"] < 0.55
    )
    s3_split_ok = all(t_s3[hk]["split_residual"] <= 1e-14 for hk in ("0.0", "0.3", "1.0"))
    s3_na_ok = (
        t_s3["0.0"]["S_nonAbelian"] > 1.0
        and t_s3["0.3"]["S_nonAbelian"] > 0.3
        and all(t_z2[hk]["S_nonAbelian"] == 0.0 for hk in ("0.0", "0.3", "1.0"))
        and t_s3["1.0"]["S_nonAbelian"] < t_s3["0.3"]["S_nonAbelian"] < t_s3["0.0"]["S_nonAbelian"]
        and t_s3["1.0"]["S_distill"] < 0.5 * t_s3["0.0"]["S_distill"]
    )
    p3_ok = s3_topo_ok and s3_split_ok and s3_na_ok

    # 4. P_NA_XXZ_PINNED_METRIC
    chk = pin["L10_ed_crosscheck"]
    hs_map = pin["L32_by_h_stag"]
    p4_ok = (
        chk["energy_diff"] < 1e-8
        and chk["S_mid_diff"] < 1e-8
        and hs_map["0.0"]["metric_low_cut"]["mi_mid_d10"] > 0.05
        and hs_map["1e-02"]["metric_low_cut"]["mi_mid_d10"] < 1e-3
        and (hs_map["0.0"]["S_half"] - hs_map["1e-02"]["S_half"]) > 0.50
        and all(
            hs_map[k]["metric_low_cut"]["disconnected_pairs"] == 0
            and hs_map[k]["metric_low_cut"]["corr_1d"] > 0.99
            and hs_map[k]["metric_low_cut"]["corr_1d"] > hs_map[k]["metric_low_cut"]["corr_log1d"]
            for k in ("1e-04", "1e-02", "1e-01")
        )
    )

    # 5. P_NA_QNEC_UV_CROSSOVER
    xxz_uv = uvc["L64_xxz_uv_by_delta"]
    xxz_uv_ok = all(
        xxz_uv[dk]["by_sigma"]["0.8"]["qnec_by_h"]["1"]["spatial_max_res"]
        > xxz_uv[dk]["by_sigma"]["1.2"]["qnec_by_h"]["1"]["spatial_max_res"]
        > xxz_uv[dk]["by_sigma"]["2.5"]["qnec_by_h"]["1"]["spatial_max_res"]
        and xxz_uv[dk]["by_sigma"]["0.8"]["qnec_by_h"]["1"]["spatial_max_res"] > tol
        and xxz_uv[dk]["by_sigma"]["2.5"]["qnec_by_h"]["1"]["spatial_max_res"] <= tol
        and all(
            xxz_uv[dk]["by_sigma"][sk]["qnec_by_h"]["2"]["spatial_max_res"] <= tol
            and xxz_uv[dk]["by_sigma"][sk]["qnec_by_h"]["2"]["null_ray_max_res"] <= tol
            for sk in ("1.2", "2.5")
        )
        for dk in ("0.0", "0.5", "1.0")
    )
    mfi_uv = uvc["L32_mfi_uv"]["by_sigma"]
    mfi_uv_ok = (
        mfi_uv["0.8"]["qnec_by_h"]["1"]["spatial_max_res"]
        > mfi_uv["2.5"]["qnec_by_h"]["1"]["spatial_max_res"]
        and all(
            mfi_uv[sk]["qnec_by_h"]["2"]["spatial_max_res"] <= tol
            and mfi_uv[sk]["qnec_by_h"]["2"]["max_non_saturation_slack"] > 0.05
            for sk in ("1.2", "2.5")
        )
    )
    p5_ok = xxz_uv_ok and mfi_uv_ok

    # 6. P_NA_COLLIDING_SPINONS
    coll = uvc["L64_colliding_spinons_by_delta"]
    coll_each_ok = all(
        coll[dk]["continuity_max_err"] < 2e-3
        and coll[dk]["tebd_max_trunc_err"] < 1e-6
        and coll[dk]["v_E_front"] <= 1.2 * coll[dk]["v_s"]
        and coll[dk]["dS_mid_peak"] > coll[dk]["dS_mid_t0"] + 0.02
        and coll[dk]["all_time_h2_max_res"] <= tol
        and coll[dk]["peak_interacting_slack"] > 0.05
        for dk in ("0.0", "0.5", "1.0")
    )
    coll_vel_ok = coll["1.0"]["v_E_front"] > coll["0.5"]["v_E_front"] > coll["0.0"]["v_E_front"]
    p6_ok = coll_each_ok and coll_vel_ok

    flags = [
        ("P_NA_SU2_CONFINEMENT", p1_ok),
        ("P_NA_SU2_ENTANGLEMENT", p2_ok),
        ("P_NA_S3_QUANTUM_DOUBLE", p3_ok),
        ("P_NA_XXZ_PINNED_METRIC", p4_ok),
        ("P_NA_QNEC_UV_CROSSOVER", p5_ok),
        ("P_NA_COLLIDING_SPINONS", p6_ok),
    ]
    verdicts = {pid: ("SUPPORTED" if ok else "DEFEATED") for pid, ok in flags}
    return {
        "verdicts": verdicts,
        "supported_count": sum(1 for _, ok in flags if ok),
        "defeated_count": sum(1 for _, ok in flags if not ok),
    }


def render_results_md(res: dict[str, Any]) -> str:
    ev = res["evaluation"]
    v = ev["verdicts"]
    su2 = res["su2"]
    s3 = res["s3"]
    pin = res["pinned_xxz"]
    uvc = res["uv_and_collision"]

    lines = [
        "# PGA5 Track 1 Results: Non-Abelian SU(2)/S_3 Gauge Entanglement, Pinned XXZ Metric, UV QNEC Crossover & Colliding Spinon Shockwaves",
        "",
        f"- **Preregistration SHA-256:** `{res['preregistration_sha256']}`",
        f"- **Verdict Tally:** `{ev['supported_count']} SUPPORTED / {ev['defeated_count']} DEFEATED` (`NEVER_CERTIFIED_BY_FINITE_LOGS = True`)",
        f"- **Total Runtime:** `{res['runtime_seconds']:.2f} s`",
        "",
        "## 1. Preregistered Verdicts",
        "",
        "| ID | Status | Key Measured Evidence |",
        "|---|---|---|",
    ]

    e8 = su2["by_L_heavy"]["8"]
    vh = su2["L8_static_qqbar"]["heavy"]["V_by_r"]
    vl = su2["L8_static_qqbar"]["light"]["V_by_r"]
    lines.append(
        f"| `P_NA_SU2_CONFINEMENT` | **{v['P_NA_SU2_CONFINEMENT']}** | `L=4` unred `|dE|`=`{su2['L4_unreduced_crosscheck']['E0_diff']:.2e}`; `L=8` gap `{e8['0.0']['gap']:.4f}`->`{e8['0.5']['gap']:.4f}`->`{e8['1.5']['gap']:.4f}`->`{e8['3.0']['gap']:.4f}`; light `m=0.1` gap `{su2['light_quark_g30']['8']['gap']:.4f}`; `V_l(5)-V_l(3)`=`{vl['5']-vl['3']:.4f}` |"
    )
    max_su2_res = max(
        su2["by_L_heavy"][str(L)][gk]["entanglement"]["split_residual"]
        for L in (4, 6, 8) for gk in ("0.0", "0.5", "1.5", "3.0")
    )
    lines.append(
        f"| `P_NA_SU2_ENTANGLEMENT` | **{v['P_NA_SU2_ENTANGLEMENT']}** | Max 3-term split residual `{max_su2_res:.2e}`; `L=8` `S_nonAbelian` `{e8['0.0']['entanglement']['S_nonAbelian']:.4f}`->`{e8['0.5']['entanglement']['S_nonAbelian']:.4f}`->`{e8['1.5']['entanglement']['S_nonAbelian']:.4f}`->`{e8['3.0']['entanglement']['S_nonAbelian']:.4f}` |"
    )
    ts3 = s3["s3_2x2_torus"]
    t_z2 = s3["z2_2x2_control"]
    lines.append(
        f"| `P_NA_S3_QUANTUM_DOUBLE` | **{v['P_NA_S3_QUANTUM_DOUBLE']}** | `E7-E0(0)`=`{ts3['0.0']['E7_minus_E0']:.1e}`, `E8-E0(0)`=`{ts3['0.0']['E8_minus_E0']:.4f}`, `E1-E0(1.0)`=`{ts3['1.0']['E1_minus_E0']:.4f}`; `S_na` `{ts3['0.0']['S_nonAbelian']:.4f}`->`{ts3['0.3']['S_nonAbelian']:.4f}`->`{ts3['1.0']['S_nonAbelian']:.4f}`; max res `{max(ts3[k]['split_residual'] for k in ('0.0','0.3','1.0')):.2e}` |"
    )
    hs = pin["L32_by_h_stag"]
    lines.append(
        f"| `P_NA_XXZ_PINNED_METRIC` | **{v['P_NA_XXZ_PINNED_METRIC']}** | `L=10` `|dE|`=`{pin['L10_ed_crosscheck']['energy_diff']:.2e}`; `MI(10)` `{hs['0.0']['metric_low_cut']['mi_mid_d10']:.2e}`->`{hs['1e-02']['metric_low_cut']['mi_mid_d10']:.2e}`; `corr_1d` `{hs['0.0']['metric_low_cut']['corr_1d']:.4f}`->`{hs['1e-04']['metric_low_cut']['corr_1d']:.4f}`->`{hs['1e-02']['metric_low_cut']['corr_1d']:.4f}`->`{hs['1e-01']['metric_low_cut']['corr_1d']:.4f}` |"
    )
    uv05 = uvc["L64_xxz_uv_by_delta"]["0.5"]["by_sigma"]
    lines.append(
        f"| `P_NA_QNEC_UV_CROSSOVER` | **{v['P_NA_QNEC_UV_CROSSOVER']}** | `L=64 (Delta=0.5)` `h=1` `{uv05['0.8']['qnec_by_h']['1']['spatial_max_res']:+.5f}` (`0.8`) -> `{uv05['1.2']['qnec_by_h']['1']['spatial_max_res']:+.5f}` (`1.2`) -> `{uv05['2.5']['qnec_by_h']['1']['spatial_max_res']:+.5f}` (`2.5`); `h=2` (`1.2`) `{uv05['1.2']['qnec_by_h']['2']['spatial_max_res']:+.5f}` |"
    )
    coll = uvc["L64_colliding_spinons_by_delta"]
    lines.append(
        f"| `P_NA_COLLIDING_SPINONS` | **{v['P_NA_COLLIDING_SPINONS']}** | `v_E_front` `{coll['0.0']['v_E_front']:.3f}`/`{coll['0.5']['v_E_front']:.3f}`/`{coll['1.0']['v_E_front']:.3f}` vs `v_s` `{coll['0.0']['v_s']:.3f}`/`{coll['0.5']['v_s']:.3f}`/`{coll['1.0']['v_s']:.3f}`; all-time `h=2` max res `{max(coll[d]['all_time_h2_max_res'] for d in ('0.0','0.5','1.0')):+.5f}` |"
    )

    lines.extend([
        "",
        "## 2. (a) 1+1D SU(2) Kogut-Susskind Confinement & 3-Term Entanglement (`L=8`, `dim=1702`)",
        "",
        "| `m_q/J` | `g^2 a/J` | `E0` | `gap` | `<E^2>` | `S_ext` | `H_center` | `sum p_j ln(2j+1)` | `S_distill` | Split Res |",
        "|---|---|---|---|---|---|---|---|---|---|",
    ])
    for gk in ("0.0", "0.5", "1.5", "3.0"):
        x = e8[gk]
        e = x["entanglement"]
        lines.append(
            f"| 0.5 | {gk} | {x['E0']:.6f} | {x['gap']:.5f} | {x['avg_E2']:.5f} | {e['S_ext']:.6f} | {e['H_center']:.6f} | {e['S_nonAbelian']:.6f} | {e['S_distill']:.6f} | {e['split_residual']:.2e} |"
        )
    xl = su2["light_quark_g30"]["8"]
    el = xl["entanglement"]
    lines.append(
        f"| 0.1 | 3.0 | {xl['E0']:.6f} | {xl['gap']:.5f} | {xl['avg_E2']:.5f} | {el['S_ext']:.6f} | {el['H_center']:.6f} | {el['S_nonAbelian']:.6f} | {el['S_distill']:.6f} | {el['split_residual']:.2e} |"
    )
    lines.extend([
        "",
        f"Static `Q-Qbar` potential `V(r=1..5)` (`L=8, g^2=1.5`): heavy (`m=0.5`) = `{[round(vh[str(r)], 4) for r in (1,2,3,4,5)]}`, light (`m=0.1`) = `{[round(vl[str(r)], 4) for r in (1,2,3,4,5)]}`.",
        "",
        "## 3. (b) 2+1D S_3 Quantum Double vs Z_2 Control (`2x2` Torus)",
        "",
        "| Gauge Group | `h/Jp` | `E0` | `E1-E0` | `<B_p>` | `S_ext` | `H_center` | `sum p_R ln(dim R)` | `S_distill` | Split Res |",
        "|---|---|---|---|---|---|---|---|---|---|",
    ])
    for hk in ("0.0", "0.3", "1.0"):
        x = ts3[hk]
        lines.append(
            f"| `S_3` (`dim=1393`) | {hk} | {x['E0']:.5f} | {x['E1_minus_E0']:.5f} | {x['avg_Bp']:.4f} | {x['S_ext']:.6f} | {x['H_center']:.6f} | {x['S_nonAbelian']:.6f} | {x['S_distill']:.6f} | {x['split_residual']:.2e} |"
        )
        z = t_z2[hk]
        lines.append(
            f"| `Z_2` (`dim=32`) | {hk} | {z['E0']:.5f} | {z['E3_minus_E0']:.5f} | n/a | {z['S_ext']:.6f} | {z['H_center']:.6f} | {z['S_nonAbelian']:.6f} | {z['S_distill']:.6f} | {z['split_residual']:.2e} |"
        )

    lines.extend([
        "",
        "## 4. (c) Resolving `P_MB_XXZ_METRIC` (`L=32, Delta=2.0` Staggered Pinning)",
        "",
        "| `h_stag` | `E0` | `S_half` | `MI(10)` | `corr_1d` (`1e-7`) | `corr_log1d` (`1e-7`) | Disc Pairs |",
        "|---|---|---|---|---|---|---|",
    ])
    for k in ("0.0", "1e-04", "1e-02", "1e-01"):
        x = hs[k]
        m = x["metric_low_cut"]
        lines.append(
            f"| {k} | {x['ground_energy']:.6f} | {x['S_half']:.5f} | {m['mi_mid_d10']:.2e} | {m['corr_1d']:.5f} | {m['corr_log1d']:.5f} | {m['disconnected_pairs']} |"
        )

    lines.extend([
        "",
        "## 5. (d) UV Crossover (`sigma in {0.8, 1.2, 2.5}`) & Colliding Chiral Spinon Shockwaves (`L=64`)",
        "",
        "| System / Delta | `sigma` | `h=1` spat | `h=2` spat | `h=2` null-ray | `h=2` slack |",
        "|---|---|---|---|---|---|",
    ])
    for dk in ("0.0", "0.5", "1.0"):
        for sk in ("0.8", "1.2", "2.5"):
            q = uvc["L64_xxz_uv_by_delta"][dk]["by_sigma"][sk]["qnec_by_h"]
            lines.append(
                f"| XXZ `L=64` (`Delta={dk}`) | {sk} | {q['1']['spatial_max_res']:+.5f} | {q['2']['spatial_max_res']:+.5f} | {q['2']['null_ray_max_res']:+.5f} | {q['2']['max_non_saturation_slack']:.4f} |"
            )
    for sk in ("0.8", "1.2", "2.5"):
        q = uvc["L32_mfi_uv"]["by_sigma"][sk]["qnec_by_h"]
        lines.append(
            f"| MFI `L=32` (`hx=1.05, hz=0.5`) | {sk} | {q['1']['spatial_max_res']:+.5f} | {q['2']['spatial_max_res']:+.5f} | n/a | {q['2']['max_non_saturation_slack']:.4f} |"
        )

    lines.extend([
        "",
        "### Colliding Counter-Propagating Chiral Spinon Packets (`+k0` vs `-k0`)",
        "",
        "| `Delta` | `v_s` | `v_E_front` | `v_E/v_s` | `dS_mid(0)` | `dS_mid(peak)` | `t_peak * v_s` | All-Time `h=2` Max Res | Peak Slack | Cont Err |",
        "|---|---|---|---|---|---|---|---|---|---|",
    ])
    for dk in ("0.0", "0.5", "1.0"):
        c = coll[dk]
        lines.append(
            f"| {dk} | {c['v_s']:.4f} | {c['v_E_front']:.4f} | {c['v_E_over_v_s']:.3f} | {c['dS_mid_t0']:.5f} | {c['dS_mid_peak']:.5f} | {c['t_coll_peak_vs']:.2f} | {c['all_time_h2_max_res']:+.5f} | {c['peak_interacting_slack']:.4f} | {c['continuity_max_err']:.2e} |"
        )
    return "\n".join(lines) + "\n"


def run_all() -> dict[str, Any]:
    t0 = time.time()
    prereg = json.loads(PREREG_PATH.read_text(encoding="utf-8"))
    prereg_sha = hashlib.sha256(PREREG_PATH.read_bytes()).hexdigest()
    params = prereg["parameters"]
    lib = load_c_kernel()

    data = {
        "su2": run_su2_study(lib, params),
        "s3": run_s3_study(lib, params),
        "pinned_xxz": run_pinned_xxz_metric_study(lib, params),
        "uv_and_collision": run_uv_and_collision_study(lib, params),
    }
    evaluation = evaluate_predictions(data, params)
    return {
        "schema_version": 1,
        "NEVER_CERTIFIED_BY_FINITE_LOGS": NEVER_CERTIFIED_BY_FINITE_LOGS,
        "preregistration_sha256": prereg_sha,
        "runtime_seconds": time.time() - t0,
        "parameters": params,
        **data,
        "evaluation": evaluation,
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Run PGA5 Track 1 Non-Abelian Gauge & Shockwave QNEC Lab.")
    ap.add_argument("--write", action="store_true", help="Write RESULTS.json and RESULTS.md.")
    args = ap.parse_args(argv)
    res = run_all()
    if args.write:
        RESULTS_JSON_PATH.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")
        RESULTS_MD_PATH.write_text(render_results_md(res), encoding="utf-8")
    ev = res["evaluation"]
    print(f"PGA5 Track 1 complete in {res['runtime_seconds']:.2f}s: {ev['supported_count']} SUPPORTED / {ev['defeated_count']} DEFEATED")
    for pid, status in ev["verdicts"].items():
        print(f"  {pid}: {status}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
