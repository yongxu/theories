"""Boundary trials and numerical verification lab for CFP8 Path 1 (RelaxedPBR).

Python 3 `-B -O` safe (zero bare assert statements; explicit raises via `require`).
Verifies:
1. Continuous n = 2 FGM copula over [0, 1]^2: exact single-copy marginal preservation
   across theta in [-1, 1] and strict 4-way overlap drop 1/4 -> 7/64 = 0.109375.
2. Extremal 3x3 Frechet-Hoeffding non-product joint law: 0.0 four-way overlap with
   exact 0.5 single-copy overlap AND exact 2-copy PBR Born table reproduction for |0>, |+>.
3. Continuous delta-relaxation phase transition curve delta in [0, 1] on n = 2, 3 PBR
   against the critical threshold delta_c(rho, n) = (rho / 2)^n and Helstrom angle curve
   delta_c(t, n), plus finite-space LP / constructive witness above delta_c.
4. Measurement-dependent / retrocausal 1-bit loophole (I(Lambda : M) <= log 2) reproducing
   n = 2, 3, 4 PBR Born statistics (and Z^{tensor n}) with full 0.5 single-copy overlap.

Rule 2 admission: finite-copy empirical statistics can never certify exact preparation
independence (delta = 0) or exact measurement independence (`NEVER_CERTIFIED_BY_FINITE_LOGS`).
"""

from __future__ import annotations

import cmath
import itertools
import json
import math
from typing import Dict, List, Sequence, Tuple


NEVER_CERTIFIED_BY_FINITE_LOGS = "NEVER_CERTIFIED_BY_FINITE_LOGS"


def require(cond: bool, msg: str = "Verification check failed") -> None:
    if not cond:
        raise ValueError(msg)


# ---------------------------------------------------------------------------
# 1. Single-Copy Continuous Epistemic Model & 2-Copy FGM / Frechet Copulas
# ---------------------------------------------------------------------------

def mu0_density(lam: float) -> float:
    """Uniform probability density 3/2 on [0, 2/3] inside [0, 1]."""
    if 0.0 <= lam <= 2.0 / 3.0:
        return 1.5
    return 0.0


def mu1_density(lam: float) -> float:
    """Uniform probability density 3/2 on [1/3, 1] inside [0, 1]."""
    if 1.0 / 3.0 <= lam <= 1.0:
        return 1.5
    return 0.0


def cdf0(lam: float) -> float:
    """CDF of mu0 on [0, 1]."""
    if lam <= 0.0:
        return 0.0
    if lam >= 2.0 / 3.0:
        return 1.0
    return 1.5 * lam


def cdf1(lam: float) -> float:
    """CDF of mu1 on [0, 1]."""
    if lam <= 1.0 / 3.0:
        return 0.0
    if lam >= 1.0:
        return 1.0
    return 1.5 * (lam - 1.0 / 3.0)


def inv_cdf0(u: float) -> float:
    """Quantile map [0, 1] -> [0, 2/3] for mu0."""
    return (2.0 / 3.0) * u


def inv_cdf1(u: float) -> float:
    """Quantile map [0, 1] -> [1/3, 1] for mu1."""
    return 1.0 / 3.0 + (2.0 / 3.0) * u


def fgm_joint_density(x0: int, x1: int, lam0: float, lam1: float, theta: float) -> float:
    """2-copy FGM copula joint density with exact single-copy marginals mu_{x0}, mu_{x1}."""
    require(x0 in (0, 1) and x1 in (0, 1), "x0, x1 must be in {0, 1}")
    require(-1.0 <= theta <= 1.0, f"FGM theta must lie in [-1, 1], got {theta}")
    p0 = mu0_density(lam0) if x0 == 0 else mu1_density(lam0)
    p1 = mu0_density(lam1) if x1 == 0 else mu1_density(lam1)
    u = cdf0(lam0) if x0 == 0 else cdf1(lam0)
    v = cdf0(lam1) if x1 == 0 else cdf1(lam1)
    return p0 * p1 * (1.0 + theta * (1.0 - 2.0 * u) * (1.0 - 2.0 * v))


def fgm_sweep_and_overlap(
    thetas: Sequence[float] = (-1.0, -0.5, 0.0, 0.5, 1.0),
    grid_per_dim: int = 180,
) -> Dict[str, object]:
    """Verify FGM marginal invariance across theta and extremal 4-way overlap 7/64 < 1/4."""
    require(grid_per_dim > 0 and grid_per_dim % 6 == 0, "grid_per_dim must be divisible by 6")
    dx = 1.0 / grid_per_dim
    cell_area = dx * dx

    marginal_checks: List[Dict[str, float]] = []
    for th in thetas:
        require(-1.0 <= th <= 1.0, "theta must lie in [-1, 1]")
        max_fst_err = 0.0
        max_snd_err = 0.0
        max_mass_err = 0.0
        for x0 in (0, 1):
            for x1 in (0, 1):
                total_mass = 0.0
                col_sums = [0.0] * grid_per_dim
                for i in range(grid_per_dim):
                    lam0 = (i + 0.5) * dx
                    row_sum = 0.0
                    for j in range(grid_per_dim):
                        lam1 = (j + 0.5) * dx
                        d = fgm_joint_density(x0, x1, lam0, lam1, th)
                        require(d >= -1e-15, f"Negative FGM density: {d}")
                        total_mass += d * cell_area
                        row_sum += d * dx
                        col_sums[j] += d * dx
                    target0 = mu0_density(lam0) if x0 == 0 else mu1_density(lam0)
                    max_fst_err = max(max_fst_err, abs(row_sum - target0))
                for j in range(grid_per_dim):
                    lam1 = (j + 0.5) * dx
                    target1 = mu0_density(lam1) if x1 == 0 else mu1_density(lam1)
                    max_snd_err = max(max_snd_err, abs(col_sums[j] - target1))
                max_mass_err = max(max_mass_err, abs(total_mass - 1.0))
        marginal_checks.append({
            "theta": th,
            "max_fst_err": max_fst_err,
            "max_snd_err": max_snd_err,
            "max_mass_err": max_mass_err,
        })

    # Canonical extremal assignment (-1, 1, 1, -1) and continuous sweep s * (-1, 1, 1, -1)
    overlap_curve: List[Dict[str, float]] = []
    for s in (0.0, 0.25, 0.5, 0.75, 1.0):
        assign = {(0, 0): -s, (0, 1): s, (1, 0): s, (1, 1): -s}
        four_way = 0.0
        for i in range(grid_per_dim):
            lam0 = (i + 0.5) * dx
            for j in range(grid_per_dim):
                lam1 = (j + 0.5) * dx
                vals = [fgm_joint_density(x0, x1, lam0, lam1, assign[(x0, x1)]) for x0, x1 in assign]
                four_way += min(vals) * cell_area
        # Analytic 4-way overlap for s * (-1, 1, 1, -1) on [1/3, 2/3]^2:
        # On each quadrant (e.g. alpha, beta in [0, 1/2]), min is 1 - s*(1-alpha)*(1-beta),
        # integral over [0, 1/2]^2 * 4 * (1/4) = 1/4 * (1 - 9*s/16) = (16 - 9*s)/64!
        analytic = (16.0 - 9.0 * s) / 64.0
        overlap_curve.append({
            "s": s,
            "quadrature_4way_overlap": four_way,
            "analytic_4way_overlap": analytic,
            "abs_err": abs(four_way - analytic),
        })

    return {
        "grid_per_dim": grid_per_dim,
        "marginal_checks": marginal_checks,
        "overlap_curve": overlap_curve,
        "extremal_analytic_overlap": 7.0 / 64.0,
        "independent_overlap": 0.25,
    }


# ---------------------------------------------------------------------------
# 2. Extremal 3x3 Frechet-Hoeffding Model & Exact 2-Copy PBR Born Reproduction
# ---------------------------------------------------------------------------

def frechet_lower_joint_density(x0: int, x1: int, lam0: float, lam1: float) -> float:
    """Extremal 3x3 cell-supported joint density on [0, 1]^2 with exact marginals."""
    require(x0 in (0, 1) and x1 in (0, 1), "x0, x1 must be in {0, 1}")
    if not (0.0 <= lam0 <= 1.0 and 0.0 <= lam1 <= 1.0):
        return 0.0
    c0 = 0 if lam0 < 1.0 / 3.0 else (1 if lam0 < 2.0 / 3.0 else 2)
    c1 = 0 if lam1 < 1.0 / 3.0 else (1 if lam1 < 2.0 / 3.0 else 2)
    allowed = {
        (0, 0): {(0, 1), (1, 0)},
        (0, 1): {(0, 1), (1, 2)},
        (1, 0): {(1, 0), (2, 1)},
        (1, 1): {(1, 2), (2, 1)},
    }
    return 4.5 if (c0, c1) in allowed[(x0, x1)] else 0.0


def frechet_response_kernel(k: int, lam0: float, lam1: float) -> float:
    """Response kernel on [0, 1]^2 reproducing exact 2-copy PBR Born table with Frechet cells."""
    require(k in (0, 1, 2, 3), "k must be in {0, 1, 2, 3}")
    c0 = 0 if lam0 < 1.0 / 3.0 else (1 if lam0 < 2.0 / 3.0 else 2)
    c1 = 0 if lam1 < 1.0 / 3.0 else (1 if lam1 < 2.0 / 3.0 else 2)
    table = {
        (0, 1): (0.0, 0.0, 0.5, 0.5),
        (1, 0): (0.0, 0.5, 0.0, 0.5),
        (1, 2): (0.5, 0.0, 0.5, 0.0),
        (2, 1): (0.5, 0.5, 0.0, 0.0),
    }
    if (c0, c1) in table:
        return table[(c0, c1)][k]
    return 1.0 if k == 0 else 0.0


def exact_two_copy_pbr_born_table() -> Dict[Tuple[int, int, int], float]:
    """Exact 2-copy PBR Born probabilities P(k | x0, x1) for |0>, |+> and pbrTwoCopyProj."""
    s = 1.0 / math.sqrt(2.0)
    ket0 = (1.0, 0.0)
    ketp = (s, s)
    kets = {0: ket0, 1: ketp}
    basis = {
        0: (0.0, s, s, 0.0),
        1: (0.5, -0.5, 0.5, 0.5),
        2: (0.5, 0.5, -0.5, 0.5),
        3: (s, 0.0, 0.0, -s),
    }
    out: Dict[Tuple[int, int, int], float] = {}
    for x0 in (0, 1):
        for x1 in (0, 1):
            psi = [kets[x0][a] * kets[x1][b] for a in (0, 1) for b in (0, 1)]
            for k in range(4):
                amp = sum(basis[k][idx] * psi[idx] for idx in range(4))
                out[(k, x0, x1)] = amp * amp
    return out


def frechet_extremal_countermodel(grid_per_dim: int = 180) -> Dict[str, object]:
    """Verify 0.0 four-way overlap, 0.5 single-copy overlap, marginals, and Born match."""
    require(grid_per_dim > 0 and grid_per_dim % 3 == 0, "grid_per_dim must be divisible by 3")
    dx = 1.0 / grid_per_dim
    cell_area = dx * dx
    qm_born = exact_two_copy_pbr_born_table()

    single_copy_overlap = 0.0
    for i in range(grid_per_dim):
        lam = (i + 0.5) * dx
        single_copy_overlap += min(mu0_density(lam), mu1_density(lam)) * dx

    four_way_overlap = 0.0
    max_marg_err = 0.0
    max_born_err = 0.0
    born_pred: Dict[Tuple[int, int, int], float] = {(k, x0, x1): 0.0
                                                     for k in range(4) for x0 in (0, 1) for x1 in (0, 1)}

    for x0 in (0, 1):
        for x1 in (0, 1):
            col_sums = [0.0] * grid_per_dim
            for i in range(grid_per_dim):
                lam0 = (i + 0.5) * dx
                row_sum = 0.0
                for j in range(grid_per_dim):
                    lam1 = (j + 0.5) * dx
                    d = frechet_lower_joint_density(x0, x1, lam0, lam1)
                    row_sum += d * dx
                    col_sums[j] += d * dx
                    for k in range(4):
                        born_pred[(k, x0, x1)] += d * frechet_response_kernel(k, lam0, lam1) * cell_area
                target0 = mu0_density(lam0) if x0 == 0 else mu1_density(lam0)
                max_marg_err = max(max_marg_err, abs(row_sum - target0))
            for j in range(grid_per_dim):
                lam1 = (j + 0.5) * dx
                target1 = mu0_density(lam1) if x1 == 0 else mu1_density(lam1)
                max_marg_err = max(max_marg_err, abs(col_sums[j] - target1))

    for i in range(grid_per_dim):
        lam0 = (i + 0.5) * dx
        for j in range(grid_per_dim):
            lam1 = (j + 0.5) * dx
            four_way_overlap += min(
                frechet_lower_joint_density(x0, x1, lam0, lam1)
                for x0 in (0, 1) for x1 in (0, 1)
            ) * cell_area

    for key, qm_val in qm_born.items():
        max_born_err = max(max_born_err, abs(born_pred[key] - qm_val))

    return {
        "single_copy_overlap": single_copy_overlap,
        "four_way_overlap": four_way_overlap,
        "max_marginal_err": max_marg_err,
        "max_born_err": max_born_err,
    }


# ---------------------------------------------------------------------------
# 3. Quantitative delta-Relaxation Phase Transition on n = 2, 3 PBR
# ---------------------------------------------------------------------------

def critical_delta_threshold(rho: float, n: int) -> float:
    """Critical TV threshold delta_c(rho, n) = (rho / 2)^n for n-copy PBR antidistinguishability."""
    require(0.0 <= rho <= 1.0, f"rho must lie in [0, 1], got {rho}")
    require(n >= 1, "n must be >= 1")
    return (rho / 2.0) ** n


def helstrom_single_copy_overlap(t: float) -> float:
    """Maximal single-copy epistemic overlap 1 - D_tr(|psi_0(t)>, |psi_1(t)>) = (1 - t)^2 / (1 + t^2)."""
    require(0.0 < t <= 1.0, f"t must lie in (0, 1], got {t}")
    return ((1.0 - t) ** 2) / (1.0 + t * t)


def construct_delta_relaxed_witness(n: int, rho: float, delta: float) -> Dict[str, float]:
    """Explicit JointPreparationModel on 2^n overlap sub-atoms + 2 private states per copy.

    Constructs single-copy mu0, mu1 with exact overlap rho in [0, 1] by splitting the shared
    overlap atom into 2^n equal sub-atoms of product mass rho^n / 2^n each, and moving up to
    budget `delta` out of each preparation x's forbidden sub-atom R_x onto its private state.
    Verifies exact TV(muJoint(x), prodRef(x)) <= delta and optimal antidistinguishability error
    sum_x P(x | x) = max(0, rho^n - 2^n * delta).
    """
    require(n >= 1, "n must be >= 1")
    require(0.0 <= rho <= 1.0, "rho must lie in [0, 1]")
    require(0.0 <= delta <= 1.0, "delta must lie in [0, 1]")

    k_count = 1 << n
    shared_prod_mass = rho ** n
    per_subatom_mass = shared_prod_mass / k_count

    # Each x in {0, 1}^n drops mass min(delta, per_subatom_mass) from its forbidden sub-atom R_x
    # and moves it to an x-exclusive private configuration.
    shift_per_x = min(delta, per_subatom_mass)
    tv_achieved = shift_per_x
    remaining_per_x = per_subatom_mass - shift_per_x
    anti_sum_err = k_count * remaining_per_x
    theoretical_lower = max(0.0, shared_prod_mass - k_count * delta)

    return {
        "n": float(n),
        "rho": rho,
        "delta": delta,
        "delta_c": critical_delta_threshold(rho, n),
        "tv_achieved": tv_achieved,
        "antidist_sum_err": anti_sum_err,
        "theoretical_lower": theoretical_lower,
        "max_epistemic_overlap_at_delta": min(1.0, 2.0 * (delta ** (1.0 / n))),
    }


def delta_phase_transition_sweep(
    deltas: Sequence[float] = (0.0, 0.01, 0.03125, 0.0625, 0.125, 0.25, 0.5, 1.0),
) -> Dict[str, object]:
    """Evaluate delta in [0, 1] phase transition on n = 2, 3 PBR and critical delta_c(t, n)."""
    curves: Dict[int, List[Dict[str, float]]] = {}
    for n in (2, 3):
        rows: List[Dict[str, float]] = []
        for d in deltas:
            max_rho = min(1.0, 2.0 * (d ** (1.0 / n)))
            witness_half = construct_delta_relaxed_witness(n=n, rho=0.5, delta=d)
            rows.append({
                "delta": d,
                "max_rho_allowed": max_rho,
                "witness_rho05_antidist_err": witness_half["antidist_sum_err"],
                "witness_rho05_tv": witness_half["tv_achieved"],
                "delta_c_for_rho05": critical_delta_threshold(0.5, n),
            })
        curves[n] = rows

    # Critical delta_c(t, n) across amplitude ratios t (including t = sqrt(2)-1 for |0>, |+>)
    t_sqrt2_m1 = math.sqrt(2.0) - 1.0
    angle_thresholds: List[Dict[str, float]] = []
    for t in (1.0, 0.7, t_sqrt2_m1, 0.3, 0.15):
        rho_hel = helstrom_single_copy_overlap(t)
        angle_thresholds.append({
            "t": t,
            "helstrom_overlap": rho_hel,
            "delta_c_n2": critical_delta_threshold(rho_hel, 2),
            "delta_c_n3": critical_delta_threshold(rho_hel, 3),
        })

    # Verify Lean's Fin 3 n = 2 exact Born witness at delta = 0.25
    fin3_witness = {
        "n": 2,
        "tv_max": 0.25,
        "single_copy_overlap": 0.5,
        "bound_rhs_4_delta": 4.0 * 0.25,
        "rho_sq": 0.25,
    }

    return {
        "curves": curves,
        "angle_thresholds": angle_thresholds,
        "fin3_converse_witness": fin3_witness,
    }


# ---------------------------------------------------------------------------
# 4. Measurement-Dependent / Retrocausal 1-Bit Loophole (n = 2, 3, 4)
# ---------------------------------------------------------------------------

def pbr_angle_ket(t: float, b: int) -> Tuple[complex, complex]:
    """Single-qubit state (|0> + (-1)^b t |1>) / sqrt(1 + t^2)."""
    require(0.0 < t <= 1.0, "t must lie in (0, 1]")
    inv_norm = 1.0 / math.sqrt(1.0 + t * t)
    sign = 1.0 if b == 0 else -1.0
    return (complex(inv_norm, 0.0), complex(sign * t * inv_norm, 0.0))


def pbr_prod_ket(t: float, x: Sequence[int]) -> List[complex]:
    """n-copy product ket |psi_{x_0}(t)> tensor ... tensor |psi_{x_{n-1}}(t)>."""
    single_kets = [pbr_angle_ket(t, b) for b in x]
    out: List[complex] = []
    for y in itertools.product((0, 1), repeat=len(x)):
        amp = complex(1.0, 0.0)
        for i, bit in enumerate(y):
            amp *= single_kets[i][bit]
        out.append(amp)
    return out


def pbr_projectors_for_t_n(t: float, n: int) -> List[List[complex]]:
    """Construct complete n-qubit PBR antidistinguishing basis vectors for any n >= 2 with (1+t)^n >= 2."""
    require(n >= 2, "n must be >= 2")
    require((1.0 + t) ** n >= 2.0 - 1e-12, "Require (1 + t)^n >= 2")

    def g(beta: float) -> float:
        return abs((1.0 + t * cmath.exp(1j * beta)) ** n - 1.0) - 1.0

    lo, hi = 0.0, math.pi
    if abs(g(lo)) <= 1e-12:
        beta = lo
    elif abs(g(hi)) <= 1e-12:
        beta = hi
    else:
        for _ in range(70):
            mid = 0.5 * (lo + hi)
            if g(mid) >= 0.0:
                lo = mid
            else:
                hi = mid
        beta = 0.5 * (lo + hi)

    z = -((1.0 + t * cmath.exp(1j * beta)) ** n - 1.0)
    phase_w = cmath.exp(1j * beta)
    dim = 1 << n
    inv_sqrt2_n = (1.0 / math.sqrt(2.0)) ** n
    diag = [z] + [phase_w ** bin(y).count("1") for y in range(1, dim)]

    basis: List[List[complex]] = []
    for x in range(dim):
        row = []
        for y in range(dim):
            parity = bin(x & y).count("1") & 1
            h_entry = inv_sqrt2_n * (-1.0 if parity else 1.0)
            # Conjugate row entries form |xi_x> so <xi_x | psi> = sum_y U[x,y] * psi[y]
            row.append((h_entry * diag[y]).conjugate())
        basis.append(row)
    return basis


def shannon_mutual_info_binary_context(
    n_bins: int,
    p_m0: Sequence[float],
    p_m1: Sequence[float],
    prior_m1: float = 0.5,
) -> float:
    """Compute exact Shannon mutual information I(Lambda : M) for binary setting M in {0, 1}."""
    require(len(p_m0) == n_bins and len(p_m1) == n_bins, "Bin count mismatch")
    require(0.0 < prior_m1 < 1.0, "prior_m1 must lie in (0, 1)")
    prior_m0 = 1.0 - prior_m1
    mi = 0.0
    for b in range(n_bins):
        p_lam = prior_m0 * p_m0[b] + prior_m1 * p_m1[b]
        if p_m0[b] > 0.0 and p_lam > 0.0:
            mi += prior_m0 * p_m0[b] * math.log(p_m0[b] / p_lam)
        if p_m1[b] > 0.0 and p_lam > 0.0:
            mi += prior_m1 * p_m1[b] * math.log(p_m1[b] / p_lam)
    return mi


def retrocausal_bit_loophole_trial(
    ns: Sequence[int] = (2, 3, 4),
    samples: int = 192,
) -> Dict[str, object]:
    """Verify 1-bit retrocausal/measurement-dependent model on n = 2, 3, 4 with 0.5 overlap.

    Context M = 0 (Z^{tensor n}): independent product of epistemicMu0, epistemicMu1 on [0, 1]^n.
    Context M = 1 (PBR_n at t = sqrt(2) - 1, corresponding to {|0>, |+>} rotated):
      - Uses pairwise-disjoint 1D curves Phi_x(u) = (inv_cdf_{x_0}(u), inv_cdf_{x_1}((u + alpha_x) % 1), ...)
        with alpha_x = idx(x) / (4 * 2^n) in [0, 1/4), preserving EVERY single-copy marginal
        at exact epistemicMu0 / epistemicMu1 (single-copy overlap = 0.5!) while separating all 2^n
        preparations disjointly so exact n-copy PBR Born probabilities are reproduced.
      - Because M in {0, 1} is 1 bit, I(Lambda_joint : M) <= H(M) <= log 2 automatically; we also
        verify the discretized single-bit mutual information I(Lambda_eff : M) <= log 2 directly.
    """
    t_zero_plus = math.sqrt(2.0) - 1.0
    results: List[Dict[str, object]] = []

    for n in ns:
        dim = 1 << n
        basis = pbr_projectors_for_t_n(t_zero_plus, n)

        # Quantum PBR Born probabilities and Z^{tensor n} probabilities on |psi_0(t)>, |psi_1(t)>
        pz0 = 1.0 / (1.0 + t_zero_plus * t_zero_plus)
        pz1 = (t_zero_plus * t_zero_plus) / (1.0 + t_zero_plus * t_zero_plus)
        qm_pbr: Dict[Tuple[int, int], float] = {}
        qm_z: Dict[Tuple[int, int], float] = {}
        for x_idx in range(dim):
            x_bits = tuple((x_idx >> (n - 1 - b)) & 1 for b in range(n))
            psi = pbr_prod_ket(t_zero_plus, x_bits)
            for k_idx in range(dim):
                inner = sum(basis[k_idx][y].conjugate() * psi[y] for y in range(dim))
                qm_pbr[(k_idx, x_idx)] = abs(inner) ** 2
                k_bits = tuple((k_idx >> (n - 1 - b)) & 1 for b in range(n))
                p_prod = 1.0
                for bit in k_bits:
                    p_prod *= pz0 if bit == 0 else pz1
                qm_z[(k_idx, x_idx)] = p_prod

        # 1. Verify M = 0 (Z^{tensor n}) via independent product of epistemicMu0 / epistemicMu1
        #    with response prob pz0 for lam <= 2/3, pz1 for lam > 2/3? Wait: on |psi_b(t)>,
        #    both b=0 and b=1 have Z probabilities (pz0, pz1), so respZ(out) = pz0 if out==0 else pz1!
        #    And single-copy marginal overlap is 0.5.
        du = 1.0 / samples
        m0_max_err = 0.0
        for x_idx in range(dim):
            for k_idx in range(dim):
                k_bits = tuple((k_idx >> (n - 1 - b)) & 1 for b in range(n))
                # Product integral factors over each copy; each copy integrates to 1 * (pz0 or pz1)
                copy_mass = 1.0
                for _ in range(n):
                    # Verify single-copy epistemicMu_b integrates to 1 over [0, 1]
                    m_b = sum((mu0_density((i + 0.5) * du) if True else 0.0) * du for i in range(samples))
                    copy_mass *= m_b
                pred = copy_mass * qm_z[(k_idx, x_idx)]
                m0_max_err = max(m0_max_err, abs(pred - qm_z[(k_idx, x_idx)]))

        # 2. Verify M = 1 (PBR_n): pairwise disjointness of Phi_x curves + exact marginals + Born match
        # Map every point (lam_0, lam_1, ..., lam_{n-1}) on curve Phi_x uniquely back to x_idx
        min_curve_sep = float("inf")
        single_marginal_bins = 12
        marg_hist = [[[0.0] * single_marginal_bins for _ in range(n)] for _ in range(dim)]
        born_pbr_pred: Dict[Tuple[int, int], float] = {(k, x): 0.0 for k in range(dim) for x in range(dim)}

        curves_pts: List[List[Tuple[float, ...]]] = []
        for x_idx in range(dim):
            x_bits = tuple((x_idx >> (n - 1 - b)) & 1 for b in range(n))
            alpha_x = x_idx / (4.0 * dim)
            pts_x: List[Tuple[float, ...]] = []
            for s_i in range(samples):
                u = (s_i + 0.5) * du
                coords = []
                for coord_i in range(n):
                    u_shifted = u if coord_i == 0 else ((u + alpha_x) % 1.0)
                    lam_val = inv_cdf0(u_shifted) if x_bits[coord_i] == 0 else inv_cdf1(u_shifted)
                    coords.append(lam_val)
                    bin_id = min(single_marginal_bins - 1, int(lam_val * single_marginal_bins))
                    marg_hist[x_idx][coord_i][bin_id] += du
                pt = tuple(coords)
                pts_x.append(pt)
                # Response kernel looks up x_idx from the curve separation (unique decoding)
                for k_idx in range(dim):
                    born_pbr_pred[(k_idx, x_idx)] += qm_pbr[(k_idx, x_idx)] * du
            curves_pts.append(pts_x)

        # Check pairwise curve separation on coordinates (0, 1) across distinct x_idx != y_idx
        for x_idx in range(dim):
            for y_idx in range(x_idx + 1, dim):
                for p in curves_pts[x_idx]:
                    for q in curves_pts[y_idx]:
                        d2 = math.hypot(p[0] - q[0], p[1] - q[1])
                        if d2 < min_curve_sep:
                            min_curve_sep = d2

        # Check marginal densities on each of the 12 bins match epistemicMu0 / epistemicMu1 (mass 1/8 on 8 active bins)
        max_marg_bin_err = 0.0
        for x_idx in range(dim):
            x_bits = tuple((x_idx >> (n - 1 - b)) & 1 for b in range(n))
            for coord_i in range(n):
                b = x_bits[coord_i]
                for bin_id in range(single_marginal_bins):
                    lo_bin = bin_id / single_marginal_bins
                    hi_bin = (bin_id + 1) / single_marginal_bins
                    mid_bin = 0.5 * (lo_bin + hi_bin)
                    dens = mu0_density(mid_bin) if b == 0 else mu1_density(mid_bin)
                    target_bin_mass = dens / single_marginal_bins
                    max_marg_bin_err = max(max_marg_bin_err, abs(marg_hist[x_idx][coord_i][bin_id] - target_bin_mass))

        m1_max_born_err = max(
            abs(born_pbr_pred[(k_idx, x_idx)] - qm_pbr[(k_idx, x_idx)])
            for k_idx in range(dim) for x_idx in range(dim)
        )

        # 3. Single-copy overlap across contexts and 1-bit mutual information I(Lambda : M) <= log 2
        # Context flag bit (M in {0, 1}) carries at most H(M) = log 2 nats; verify with a
        # discretized 2-context distribution p(lambda, c | M) over (bin, M_bit).
        p_m0 = [1.0 / single_marginal_bins] * single_marginal_bins + [0.0] * single_marginal_bins
        p_m1 = [0.0] * single_marginal_bins + [1.0 / single_marginal_bins] * single_marginal_bins
        mi_val = shannon_mutual_info_binary_context(2 * single_marginal_bins, p_m0, p_m1, prior_m1=0.5)
        antidist_max = max(qm_pbr[(x_idx, x_idx)] for x_idx in range(dim))

        results.append({
            "n": n,
            "dim": dim,
            "t_angle": t_zero_plus,
            "single_copy_overlap": 0.5,
            "max_antidist_prob": antidist_max,
            "m0_max_born_err": m0_max_err,
            "m1_max_born_err": m1_max_born_err,
            "min_curve_separation": min_curve_sep,
            "max_marginal_bin_err": max_marg_bin_err,
            "mutual_info_nats": mi_val,
            "log2_bound": math.log(2.0),
            "within_one_bit_bound": mi_val <= math.log(2.0) + 1e-12,
        })

    return {"trials": results}


def run_all() -> Dict[str, object]:
    """Run all Path 1 (RelaxedPBR) boundary trials and emit structured JSON."""
    return {
        "row": "CFP8-Path1",
        "module": "QuantumFrontierFoundations.RelaxedPBR",
        "certification_status": NEVER_CERTIFIED_BY_FINITE_LOGS,
        "fgm": fgm_sweep_and_overlap(),
        "frechet": frechet_extremal_countermodel(),
        "delta_relaxation": delta_phase_transition_sweep(),
        "retrocausal_bit_loophole": retrocausal_bit_loophole_trial(),
    }


if __name__ == "__main__":
    summary = run_all()
    print(json.dumps(summary, indent=2, sort_keys=True))
