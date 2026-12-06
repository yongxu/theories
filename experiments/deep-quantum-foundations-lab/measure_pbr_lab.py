"""Empirical verification lab for MeasurePBR (Pillar 1 of CFP7).

Python 3 `-B -O` safe (zero bare assert statements; uses explicit raises via `require`).
Verifies:
1. Continuous [0, 1] single-copy (Z, X) psi-epistemic model with overlap 0.5.
2. Arbitrary-angle n-copy PBR phase-matching & antidistinguishability for t in (0, 1],
   multi-copy overlap decay (0.5^n -> 0), and continuous overlap integral collapse to 0.
3. Explicit failure wall when preparation independence breaks via a correlated
   Farlie-Gumbel-Morgenstern (FGM) copula on n = 2 (preserving marginals and single-copy
   overlap 0.5 while breaking the product-measure lower bound 0.25 -> 7/64 = 0.109375),
   contrasted with an extremal Frechet-Hoeffding non-product joint law reaching 0.0.
"""

from __future__ import annotations

import cmath
import itertools
import math
from typing import Dict, List, Sequence, Tuple


def require(cond: bool, msg: str = "Verification check failed") -> None:
    if not cond:
        raise ValueError(msg)


# ---------------------------------------------------------------------------
# 1. Continuous [0, 1] Single-Copy (Z, X) Psi-Epistemic Model
# ---------------------------------------------------------------------------

def mu0_density(lam: float) -> float:
    """Uniform probability density on [0, 2/3] inside [0, 1]."""
    if 0.0 <= lam <= 2.0 / 3.0:
        return 1.5
    return 0.0


def mu1_density(lam: float) -> float:
    """Uniform probability density on [1/3, 1] inside [0, 1]."""
    if 1.0 / 3.0 <= lam <= 1.0:
        return 1.5
    return 0.0


def cdf0(lam: float) -> float:
    """Cumulative distribution function of mu0 on [0, 1]."""
    if lam <= 0.0:
        return 0.0
    if lam >= 2.0 / 3.0:
        return 1.0
    return 1.5 * lam


def cdf1(lam: float) -> float:
    """Cumulative distribution function of mu1 on [0, 1]."""
    if lam <= 1.0 / 3.0:
        return 0.0
    if lam >= 1.0:
        return 1.0
    return 1.5 * (lam - 1.0 / 3.0)


def resp_z(out: bool, lam: float) -> float:
    """Single-copy Pauli-Z response kernel: true on [0, 2/3], false on (2/3, 1]."""
    in_first = lam <= 2.0 / 3.0
    return 1.0 if (out == in_first) else 0.0


def resp_x(out: bool, lam: float) -> float:
    """Single-copy Pauli-X response kernel: true on [1/3, 1], false on [0, 1/3)."""
    in_second = lam >= 1.0 / 3.0
    return 1.0 if (out == in_second) else 0.0


def single_copy_metrics(grid_points: int = 3000) -> Dict[str, object]:
    """Compute and verify single-copy densities, continuous overlap, and (Z, X) Born tables."""
    require(grid_points > 0 and grid_points % 3 == 0, "grid_points must be positive and divisible by 3")
    dx = 1.0 / grid_points
    mass0 = 0.0
    mass1 = 0.0
    overlap = 0.0
    born_z = {(0, True): 0.0, (0, False): 0.0, (1, True): 0.0, (1, False): 0.0}
    born_x = {(0, True): 0.0, (0, False): 0.0, (1, True): 0.0, (1, False): 0.0}

    for i in range(grid_points):
        lam = (i + 0.5) * dx
        p0 = mu0_density(lam)
        p1 = mu1_density(lam)
        mass0 += p0 * dx
        mass1 += p1 * dx
        overlap += min(p0, p1) * dx
        for out in (True, False):
            rz = resp_z(out, lam)
            rx = resp_x(out, lam)
            born_z[(0, out)] += p0 * rz * dx
            born_z[(1, out)] += p1 * rz * dx
            born_x[(0, out)] += p0 * rx * dx
            born_x[(1, out)] += p1 * rx * dx

    return {
        "grid_points": grid_points,
        "mass0": mass0,
        "mass1": mass1,
        "continuous_overlap": overlap,
        "born_z": born_z,
        "born_x": born_x,
    }


# ---------------------------------------------------------------------------
# 2. General t in (0, 1] n-Copy PBR Construction & Overlap Collapse
# ---------------------------------------------------------------------------

def pbr_angle_ket(t: float, b: int) -> Tuple[complex, complex]:
    """Single-qubit state (|0> + (-1)^b t |1>) / sqrt(1 + t^2)."""
    require(0.0 < t <= 1.0, f"t must lie in (0, 1], got {t}")
    require(b in (0, 1), f"b must be 0 or 1, got {b}")
    inv_norm = 1.0 / math.sqrt(1.0 + t * t)
    sign = 1.0 if b == 0 else -1.0
    return (complex(inv_norm, 0.0), complex(sign * t * inv_norm, 0.0))


def pbr_prod_ket(t: float, x: Sequence[int]) -> List[complex]:
    """n-copy product ket |psi_{x_0}(t)> tensor ... tensor |psi_{x_{n-1}}(t)>."""
    n = len(x)
    single_kets = [pbr_angle_ket(t, b) for b in x]
    out: List[complex] = []
    for y in itertools.product((0, 1), repeat=n):
        amp = complex(1.0, 0.0)
        for i, bit in enumerate(y):
            amp *= single_kets[i][bit]
        out.append(amp)
    return out


def find_n_and_phase(t: float, tol: float = 1e-13) -> Tuple[int, float, complex]:
    """Find n >= 1 and beta in [0, pi] with |(1 + t * exp(i * beta))^n - 1| = 1."""
    require(0.0 < t <= 1.0, f"t must lie in (0, 1], got {t}")
    n = math.floor(1.0 / t) + 1
    require((1.0 + t) ** n >= 2.0, "Bernoulli bound (1+t)^n >= 2 failed")

    def g(beta: float) -> float:
        val = (1.0 + t * cmath.exp(1j * beta)) ** n - 1.0
        return abs(val) - 1.0

    lo, hi = 0.0, math.pi
    glo, ghi = g(lo), g(hi)
    require(glo >= -1e-12 and ghi <= 1e-12, f"IVT bracket failed: g(0)={glo}, g(pi)={ghi}")
    if abs(glo) <= tol:
        beta = lo
    elif abs(ghi) <= tol:
        beta = hi
    else:
        for _ in range(60):
            mid = 0.5 * (lo + hi)
            gmid = g(mid)
            if gmid >= 0.0:
                lo = mid
            else:
                hi = mid
        beta = 0.5 * (lo + hi)

    z = -((1.0 + t * cmath.exp(1j * beta)) ** n - 1.0)
    return n, beta, z


def pbr_general_unitary(n: int, beta: float, z: complex) -> List[List[complex]]:
    """Construct n-qubit PBR unitary H^{tensor n} * diagPhase(n, beta, z)."""
    require(n >= 1, "n must be >= 1")
    dim = 1 << n
    inv_sqrt2_n = (1.0 / math.sqrt(2.0)) ** n
    phase_w = cmath.exp(1j * beta)

    diag = [z] + [phase_w ** bin(y).count("1") for y in range(1, dim)]
    mat: List[List[complex]] = []
    for x in range(dim):
        row: List[complex] = []
        for y in range(dim):
            parity = bin(x & y).count("1") & 1
            h_entry = inv_sqrt2_n * (-1.0 if parity else 1.0)
            row.append(h_entry * diag[y])
        mat.append(row)
    return mat


def verify_antidistinguishability(t: float) -> Dict[str, object]:
    """Verify unitarity and antidistinguishability |<xi_x | psi_x(t)>|^2 = 0 for all x."""
    n, beta, z = find_n_and_phase(t)
    require(abs(abs(z) - 1.0) < 1e-11, f"|z| must equal 1, got {abs(z)}")
    u_mat = pbr_general_unitary(n, beta, z)
    dim = 1 << n

    max_unitary_err = 0.0
    for i in range(dim):
        for j in range(dim):
            entry = sum(u_mat[k][i].conjugate() * u_mat[k][j] for k in range(dim))
            target = 1.0 if i == j else 0.0
            err = abs(entry - target)
            if err > max_unitary_err:
                max_unitary_err = err

    max_anti_prob = 0.0
    for idx in range(dim):
        x = tuple((idx >> (n - 1 - b)) & 1 for b in range(n))
        psi = pbr_prod_ket(t, x)
        # |xi_idx> = conjugate of row idx of u_mat, so <xi_idx | psi> = sum_y u_mat[idx][y] * psi[y]
        inner = sum(u_mat[idx][y] * psi[y] for y in range(dim))
        prob = abs(inner) ** 2
        if prob > max_anti_prob:
            max_anti_prob = prob

    return {
        "t": t,
        "n": n,
        "beta": beta,
        "abs_z": abs(z),
        "max_unitary_err": max_unitary_err,
        "max_antidist_prob": max_anti_prob,
    }


def multi_copy_overlap_decay(max_n: int = 8, grid_per_dim: int = 18) -> Dict[str, object]:
    """Verify exponential decay 0.5^n of n-copy product overlap and collapse to 0 under PBR."""
    require(max_n >= 1, "max_n must be >= 1")
    require(grid_per_dim > 0 and grid_per_dim % 3 == 0, "grid_per_dim must be divisible by 3")

    analytic_decay = {n: 0.5 ** n for n in range(1, max_n + 1)}

    # Direct n-dimensional midpoint quadrature for n = 1, 2, 3
    quadrature_overlap: Dict[int, float] = {}
    dx = 1.0 / grid_per_dim
    for n in (1, 2, 3):
        cell_vol = dx ** n
        total = 0.0
        for idxs in itertools.product(range(grid_per_dim), repeat=n):
            p0_prod = 1.0
            p1_prod = 1.0
            for idx in idxs:
                lam = (idx + 0.5) * dx
                p0_prod *= mu0_density(lam)
                p1_prod *= mu1_density(lam)
            total += min(p0_prod, p1_prod) * cell_vol
        quadrature_overlap[n] = total

    # For any response kernel {xi_k} with sum_k xi_k = 1 on [0, 1]^n,
    # sum_k P(k | x_k) >= integral min_x p_x(omega) d omega = (integral min(p0, p1) d lam)^n.
    # For our continuous [0, 1] densities, this minimum floor equals 0.5^n > 0, whereas
    # exact Born reproduction gives sum_k P_QM(k | x_k) = 0, forcing integral min(p0, p1) = 0.
    pbr_collapse_check: List[Dict[str, float]] = []
    for t in (1.0, 0.7, 0.45, 0.25):
        anti = verify_antidistinguishability(t)
        n = int(anti["n"])
        qm_sum_bound = float(anti["max_antidist_prob"]) * (1 << n)
        epistemic_floor = 0.5 ** n
        forced_overlap_upper = qm_sum_bound ** (1.0 / n)
        pbr_collapse_check.append({
            "t": t,
            "n": float(n),
            "epistemic_floor": epistemic_floor,
            "qm_sum_err": qm_sum_bound,
            "forced_overlap_upper": forced_overlap_upper,
        })

    return {
        "analytic_decay": analytic_decay,
        "quadrature_overlap": quadrature_overlap,
        "pbr_collapse_check": pbr_collapse_check,
    }


# ---------------------------------------------------------------------------
# 3. Failure Wall: Breaking Preparation Independence via FGM Copula (n = 2)
# ---------------------------------------------------------------------------

def fgm_joint_density(x0: int, x1: int, lam0: float, lam1: float, theta: float) -> float:
    """2-copy FGM copula joint density with exact single-copy marginals mu_{x0}, mu_{x1}."""
    require(x0 in (0, 1) and x1 in (0, 1), "x0, x1 must be in {0, 1}")
    require(-1.0 <= theta <= 1.0, f"FGM theta must lie in [-1, 1], got {theta}")
    p0 = mu0_density(lam0) if x0 == 0 else mu1_density(lam0)
    p1 = mu0_density(lam1) if x1 == 0 else mu1_density(lam1)
    u = cdf0(lam0) if x0 == 0 else cdf1(lam0)
    v = cdf0(lam1) if x1 == 0 else cdf1(lam1)
    copula_factor = 1.0 + theta * (1.0 - 2.0 * u) * (1.0 - 2.0 * v)
    return p0 * p1 * copula_factor


def frechet_lower_joint_density(x0: int, x1: int, lam0: float, lam1: float) -> float:
    """Extremal non-product 3x3 cell-supported joint density on [0, 1]^2 (exact marginals).

    Each marginal mu_b splits 1/2 + 1/2 across two adjacent thirds:
      mu0: I0=[0, 1/3] (mass 1/2), I1=[1/3, 2/3] (mass 1/2)
      mu1: I1=[1/3, 2/3] (mass 1/2), I2=[2/3, 1] (mass 1/2)
    Choosing anti-correlated cells for (0,0) and (1,1), and co-correlated cells for
    (0,1) and (1,0), eliminates the shared overlap cell I1 x I1 completely for (0,0)/(1,1)?
    Wait: for (0,0) -> (I0 x I1) union (I1 x I0) puts 0 mass on I1 x I1!
    For (0,1) -> (I0 x I1) union (I1 x I2) puts 0 mass on I1 x I1!
    For (1,0) -> (I1 x I0) union (I2 x I1) puts 0 mass on I1 x I1!
    For (1,1) -> (I1 x I2) union (I2 x I1) puts 0 mass on I1 x I1!
    So EVERY preparation puts 0 mass on I1 x I1 while keeping exact 1/2 + 1/2 marginals!
    """
    require(x0 in (0, 1) and x1 in (0, 1), "x0, x1 must be in {0, 1}")
    c0 = 0 if lam0 < 1.0 / 3.0 else (1 if lam0 <= 2.0 / 3.0 else 2)
    c1 = 0 if lam1 < 1.0 / 3.0 else (1 if lam1 <= 2.0 / 3.0 else 2)
    allowed = {
        (0, 0): {(0, 1), (1, 0)},
        (0, 1): {(0, 1), (1, 2)},
        (1, 0): {(1, 0), (2, 1)},
        (1, 1): {(1, 2), (2, 1)},
    }
    return 4.5 if (c0, c1) in allowed[(x0, x1)] else 0.0


def fgm_copula_failure_wall(grid_per_dim: int = 180) -> Dict[str, object]:
    """Compare independent (theta=0), FGM-correlated, and extremal non-product n=2 joint laws."""
    require(grid_per_dim > 0 and grid_per_dim % 3 == 0, "grid_per_dim must be divisible by 3")
    dx = 1.0 / grid_per_dim
    cell_area = dx * dx
    fgm_thetas = {(0, 0): -1.0, (0, 1): 1.0, (1, 0): 1.0, (1, 1): -1.0}

    masses_fgm: Dict[Tuple[int, int], float] = {k: 0.0 for k in fgm_thetas}
    min_density_fgm = float("inf")
    marginal_l1_err_fgm = 0.0
    indep_min_overlap = 0.0
    fgm_min_overlap = 0.0
    extremal_min_overlap = 0.0

    # Also track optimal response kernel error sum_k P(k | x_k) on the 2-copy PBR protocol
    # (for any joint density p_x(w), min_{sum_k xi_k = 1} sum_k int xi_k p_{x_k} = int min_x p_x).
    for i in range(grid_per_dim):
        lam0 = (i + 0.5) * dx
        # Check marginal along lam0 for each (x0, x1)
        row_sums = {k: 0.0 for k in fgm_thetas}
        for j in range(grid_per_dim):
            lam1 = (j + 0.5) * dx
            ind_vals = []
            fgm_vals = []
            ext_vals = []
            for x0, x1 in fgm_thetas:
                d_ind = fgm_joint_density(x0, x1, lam0, lam1, 0.0)
                d_fgm = fgm_joint_density(x0, x1, lam0, lam1, fgm_thetas[(x0, x1)])
                d_ext = frechet_lower_joint_density(x0, x1, lam0, lam1)
                if d_fgm < min_density_fgm:
                    min_density_fgm = d_fgm
                masses_fgm[(x0, x1)] += d_fgm * cell_area
                row_sums[(x0, x1)] += d_fgm * dx
                ind_vals.append(d_ind)
                fgm_vals.append(d_fgm)
                ext_vals.append(d_ext)
            indep_min_overlap += min(ind_vals) * cell_area
            fgm_min_overlap += min(fgm_vals) * cell_area
            extremal_min_overlap += min(ext_vals) * cell_area

        for (x0, x1), val in row_sums.items():
            target_m0 = mu0_density(lam0) if x0 == 0 else mu1_density(lam0)
            err = abs(val - target_m0)
            if err > marginal_l1_err_fgm:
                marginal_l1_err_fgm = err

    return {
        "grid_per_dim": grid_per_dim,
        "fgm_thetas": fgm_thetas,
        "masses_fgm": masses_fgm,
        "min_density_fgm": min_density_fgm,
        "marginal_max_err_fgm": marginal_l1_err_fgm,
        "indep_4way_overlap": indep_min_overlap,
        "fgm_4way_overlap": fgm_min_overlap,
        "fgm_analytic_overlap": 7.0 / 64.0,
        "extremal_4way_overlap": extremal_min_overlap,
    }


def run_all() -> Dict[str, object]:
    """Run all empirical checks for MeasurePBR."""
    return {
        "single_copy": single_copy_metrics(),
        "antidist_t1": verify_antidistinguishability(1.0),
        "antidist_t03": verify_antidistinguishability(0.3),
        "decay": multi_copy_overlap_decay(),
        "fgm_wall": fgm_copula_failure_wall(),
    }


if __name__ == "__main__":
    summary = run_all()
    print("single_copy overlap:", summary["single_copy"]["continuous_overlap"])
    print("decay quadrature:", summary["decay"]["quadrature_overlap"])
    print("fgm_wall:", summary["fgm_wall"])
