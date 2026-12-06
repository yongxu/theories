"""Empirical & numerical lab for CFP7 Pillar 3: Spatial CSL & Relativistic Microcausality.

Pure-stdlib, `python3 -B -O`-safe (zero bare `assert`s for runtime checks) verification of:
1. 2D `(r_C, lambda)` CSL exclusion parameter space (matter-wave interferometry ceiling,
   non-interferometric bulk heating ceiling, macroscopic localization floor, and Firewall 1
   undetectability witness).
2. Coupled `x^2 / p^2 / H` continuous-space Lindblad moment RK4 integration, conservation laws,
   uncertainty-relation monotonicity, and truncated `l^2(N, C)` pointer-dephasing channels.
3. Algebraic relativistic microcausality across multi-qubit diamond nets (`n = 2, 3, 4`):
   spacelike commutators `[A, B] = 0`, arbitrary local CPTP Kraus no-signaling `Phi^dag(B) = B`,
   entangled Bell/GHZ CHSH correlations under no-signaling, and instantaneous collapse failure wall.
"""

from __future__ import annotations

import cmath
from dataclasses import dataclass
import math
from typing import Callable, Iterable, Sequence


@dataclass(frozen=True)
class SpatialCSLParams:
    """Coupled continuous-space CSL parameters mirroring Lean `SpatialCSLParams`."""

    lam: float
    r_c: float
    mass: float
    hbar: float
    dx: float

    def __post_init__(self) -> None:
        if self.lam <= 0.0:
            raise ValueError(f"lam must be positive, got {self.lam}")
        if self.r_c <= 0.0:
            raise ValueError(f"r_c must be positive, got {self.r_c}")
        if self.mass <= 0.0:
            raise ValueError(f"mass must be positive, got {self.mass}")
        if self.hbar <= 0.0:
            raise ValueError(f"hbar must be positive, got {self.hbar}")


def spatial_collapse_rate(p: SpatialCSLParams) -> float:
    """Coupled spatial off-diagonal coherence damping rate lambda * (1 - exp(-dx^2 / (4 r_C^2)))."""
    exponent = -(p.dx ** 2) / (4.0 * p.r_c ** 2)
    return p.lam * (-math.expm1(exponent))


def spatial_heating_power(p: SpatialCSLParams) -> float:
    """Coupled Lindblad kinetic-energy heating power hbar^2 * lambda / (4 * m * r_C^2)."""
    return (p.hbar ** 2) * p.lam / (4.0 * p.mass * (p.r_c ** 2))


def csl_momentum_diffusion(p: SpatialCSLParams) -> float:
    """Momentum variance diffusion rate D_p = hbar^2 * lambda / (2 * r_C^2)."""
    return (p.hbar ** 2) * p.lam / (2.0 * (p.r_c ** 2))


def csl_analytical_moments(
    p: SpatialCSLParams,
    var_x0: float,
    cov_xp0: float,
    var_p0: float,
    t: float,
) -> dict[str, float]:
    """Exact closed-form solutions of the coupled free + CSL Lindblad moment equations."""
    dp = csl_momentum_diffusion(p)
    power = spatial_heating_power(p)
    var_p = var_p0 + dp * t
    cov_xp = cov_xp0 + (2.0 * var_p0 / p.mass) * t + (dp / p.mass) * (t ** 2)
    var_x = (
        var_x0
        + (cov_xp0 / p.mass) * t
        + (var_p0 / (p.mass ** 2)) * (t ** 2)
        + (dp / (3.0 * (p.mass ** 2))) * (t ** 3)
    )
    e_kin = var_p / (2.0 * p.mass)
    e_kin0 = var_p0 / (2.0 * p.mass)
    robertson = var_x * var_p - 0.25 * (cov_xp ** 2)
    return {
        "var_x": var_x,
        "cov_xp": cov_xp,
        "var_p": var_p,
        "e_kin": e_kin,
        "heating_delta_e": e_kin - e_kin0,
        "expected_heating": power * t,
        "robertson_invariant": robertson,
    }


def integrate_csl_moments_rk4(
    p: SpatialCSLParams,
    var_x0: float,
    cov_xp0: float,
    var_p0: float,
    t_final: float,
    steps: int = 2000,
) -> dict[str, float]:
    """4th-order Runge-Kutta integration of d/dt(<x^2>, <xp+px>, <p^2>) under free + CSL Lindblad."""
    if t_final < 0.0:
        raise ValueError(f"t_final must be non-negative, got {t_final}")
    if steps <= 0:
        raise ValueError(f"steps must be positive, got {steps}")

    dp = csl_momentum_diffusion(p)
    dt = t_final / steps if t_final > 0.0 else 0.0

    def rhs(state: tuple[float, float, float]) -> tuple[float, float, float]:
        _, cov_xp, var_p = state
        return (
            cov_xp / p.mass,
            2.0 * var_p / p.mass,
            dp,
        )

    y = (var_x0, cov_xp0, var_p0)
    for _ in range(steps if t_final > 0.0 else 0):
        k1 = rhs(y)
        k2 = rhs((y[0] + 0.5 * dt * k1[0], y[1] + 0.5 * dt * k1[1], y[2] + 0.5 * dt * k1[2]))
        k3 = rhs((y[0] + 0.5 * dt * k2[0], y[1] + 0.5 * dt * k2[1], y[2] + 0.5 * dt * k2[2]))
        k4 = rhs((y[0] + dt * k3[0], y[1] + dt * k3[1], y[2] + dt * k3[2]))
        y = (
            y[0] + (dt / 6.0) * (k1[0] + 2.0 * k2[0] + 2.0 * k3[0] + k4[0]),
            y[1] + (dt / 6.0) * (k1[1] + 2.0 * k2[1] + 2.0 * k3[1] + k4[1]),
            y[2] + (dt / 6.0) * (k1[2] + 2.0 * k2[2] + 2.0 * k3[2] + k4[2]),
        )

    var_x, cov_xp, var_p = y
    e_kin = var_p / (2.0 * p.mass)
    e_kin0 = var_p0 / (2.0 * p.mass)
    robertson = var_x * var_p - 0.25 * (cov_xp ** 2)
    return {
        "var_x": var_x,
        "cov_xp": cov_xp,
        "var_p": var_p,
        "e_kin": e_kin,
        "heating_delta_e": e_kin - e_kin0,
        "robertson_invariant": robertson,
    }


def visibility_lam_ceiling(r_c: float, dx: float, t_int: float, v_obs: float) -> float:
    """Upper bound on lambda from interferometric visibility v_obs <= exp(-Gamma * t_int)."""
    if r_c <= 0.0 or dx == 0.0 or t_int <= 0.0 or not (0.0 < v_obs <= 1.0):
        raise ValueError("Invalid parameters for visibility ceiling")
    factor = -math.expm1(-(dx ** 2) / (4.0 * (r_c ** 2)))
    return (-math.log(v_obs) / t_int) / factor


def heating_lam_ceiling(r_c: float, mass: float, hbar: float, p_obs: float) -> float:
    """Upper bound on lambda from calorimetric power spatialHeatingPower <= p_obs."""
    if r_c <= 0.0 or mass <= 0.0 or hbar <= 0.0 or p_obs <= 0.0:
        raise ValueError("Invalid parameters for heating ceiling")
    return 4.0 * mass * (r_c ** 2) * p_obs / (hbar ** 2)


def macroscopic_lam_floor(r_c: float, dx_macro: float, n_macro: float, tau_loc: float) -> float:
    """Lower bound on lambda so N_macro nucleons localize within tau_loc."""
    if r_c <= 0.0 or dx_macro == 0.0 or n_macro <= 0.0 or tau_loc <= 0.0:
        raise ValueError("Invalid parameters for macroscopic localization floor")
    factor = -math.expm1(-(dx_macro ** 2) / (4.0 * (r_c ** 2)))
    return 1.0 / (n_macro * tau_loc * factor)


def undetectable_csl_witness(
    mass: float,
    hbar: float,
    t_int: float,
    dx: float,
    eps_v: float,
    eps_p: float,
    r_c: float = 1.0,
) -> SpatialCSLParams:
    """Constructive Firewall-1 witness falling under both (eps_v, eps_p) thresholds."""
    if mass <= 0.0 or hbar <= 0.0 or t_int <= 0.0 or eps_v <= 0.0 or eps_p <= 0.0 or r_c <= 0.0:
        raise ValueError("All threshold and scale inputs must be positive")
    lam_v = eps_v / t_int
    lam_p = 4.0 * mass * (r_c ** 2) * eps_p / (hbar ** 2)
    lam = 0.5 * min(lam_v, lam_p)
    return SpatialCSLParams(lam=lam, r_c=r_c, mass=mass, hbar=hbar, dx=dx)


def scan_csl_exclusion_space(
    r_c_exponents: Sequence[float] | None = None,
    lam_exponents: Sequence[float] | None = None,
    dx_interf: float = 1.0e-6,
    t_interf: float = 1.0,
    v_obs: float = 0.99,
    mass_heat: float = 1.67262192369e-27,
    p_obs: float = 1.0e-35,
    dx_macro: float = 1.0e-4,
    n_macro: float = 1.0e18,
    tau_loc: float = 1.0e-2,
    hbar: float = 1.054571817e-34,
) -> dict[str, object]:
    """Map the 2D (r_C, lambda) CSL exclusion grid across all three experimental boundaries."""
    if r_c_exponents is None:
        r_c_exponents = [(-9.0 + 0.5 * k) for k in range(15)]  # 10^-9 .. 10^-2 m
    if lam_exponents is None:
        lam_exponents = [(-20.0 + 1.0 * k) for k in range(25)]  # 10^-20 .. 10^4 s^-1

    counts: dict[str, int] = {
        "excluded_both_ceilings": 0,
        "excluded_interferometry": 0,
        "excluded_heating": 0,
        "excluded_macro_floor": 0,
        "unexcluded_window": 0,
    }
    unexcluded_points: list[tuple[float, float]] = []
    ceilings_by_rc: list[dict[str, float]] = []

    for exp_rc in r_c_exponents:
        r_c = 10.0 ** exp_rc
        c_interf = visibility_lam_ceiling(r_c, dx_interf, t_interf, v_obs)
        c_heat = heating_lam_ceiling(r_c, mass_heat, hbar, p_obs)
        f_macro = macroscopic_lam_floor(r_c, dx_macro, n_macro, tau_loc)
        ceilings_by_rc.append(
            {
                "r_c": r_c,
                "lam_max_interf": c_interf,
                "lam_max_heat": c_heat,
                "lam_joint_ceiling": min(c_interf, c_heat),
                "lam_macro_floor": f_macro,
            }
        )
        for exp_lam in lam_exponents:
            lam = 10.0 ** exp_lam
            ex_i = lam > c_interf
            ex_h = lam > c_heat
            ex_m = lam < f_macro
            if ex_i and ex_h:
                counts["excluded_both_ceilings"] += 1
            elif ex_i:
                counts["excluded_interferometry"] += 1
            elif ex_h:
                counts["excluded_heating"] += 1
            elif ex_m:
                counts["excluded_macro_floor"] += 1
            else:
                counts["unexcluded_window"] += 1
                unexcluded_points.append((r_c, lam))

    total = len(r_c_exponents) * len(lam_exponents)
    return {
        "total_points": total,
        "counts": counts,
        "unexcluded_points": unexcluded_points,
        "ceilings_by_rc": ceilings_by_rc,
    }


# ---------------------------------------------------------------------------
# Complex matrix algebra helpers (pure stdlib, exact diamond-net verification)
# ---------------------------------------------------------------------------

Matrix = list[list[complex]]


def mat_zero(n: int) -> Matrix:
    return [[0j for _ in range(n)] for _ in range(n)]


def mat_identity(n: int) -> Matrix:
    return [[(1.0 + 0j) if i == j else 0j for j in range(n)] for i in range(n)]


def mat_add(a: Matrix, b: Matrix) -> Matrix:
    n = len(a)
    return [[a[i][j] + b[i][j] for j in range(n)] for i in range(n)]


def mat_sub(a: Matrix, b: Matrix) -> Matrix:
    n = len(a)
    return [[a[i][j] - b[i][j] for j in range(n)] for i in range(n)]


def mat_scale(c: complex, a: Matrix) -> Matrix:
    n = len(a)
    return [[c * a[i][j] for j in range(n)] for i in range(n)]


def mat_mul(a: Matrix, b: Matrix) -> Matrix:
    n = len(a)
    m = len(b[0])
    k_len = len(b)
    out = [[0j for _ in range(m)] for _ in range(n)]
    for i in range(n):
        for k in range(k_len):
            aik = a[i][k]
            if aik == 0j:
                continue
            for j in range(m):
                out[i][j] += aik * b[k][j]
    return out


def mat_dagger(a: Matrix) -> Matrix:
    rows = len(a)
    cols = len(a[0])
    return [[a[j][i].conjugate() for j in range(rows)] for i in range(cols)]


def mat_trace(a: Matrix) -> complex:
    return sum((a[i][i] for i in range(len(a))), 0j)


def mat_commutator(a: Matrix, b: Matrix) -> Matrix:
    return mat_sub(mat_mul(a, b), mat_mul(b, a))


def mat_max_abs(a: Matrix) -> float:
    return max((abs(v) for row in a for v in row), default=0.0)


def mat_kronecker(a: Matrix, b: Matrix) -> Matrix:
    ra, ca = len(a), len(a[0])
    rb, cb = len(b), len(b[0])
    out = [[0j for _ in range(ca * cb)] for _ in range(ra * rb)]
    for ia in range(ra):
        for ja in range(ca):
            val = a[ia][ja]
            if val == 0j:
                continue
            for ib in range(rb):
                for jb in range(cb):
                    out[ia * rb + ib][ja * cb + jb] = val * b[ib][jb]
    return out


def kron_all(mats: Sequence[Matrix]) -> Matrix:
    if not mats:
        raise ValueError("Need at least one matrix for Kronecker product")
    acc = mats[0]
    for m in mats[1:]:
        acc = mat_kronecker(acc, m)
    return acc


def pauli_matrices() -> dict[str, Matrix]:
    return {
        "I": [[1 + 0j, 0j], [0j, 1 + 0j]],
        "X": [[0j, 1 + 0j], [1 + 0j, 0j]],
        "Y": [[0j, -1j], [1j, 0j]],
        "Z": [[1 + 0j, 0j], [0j, -1 + 0j]],
    }


def truncated_l2_dephasing_apply(
    p: SpatialCSLParams,
    t: float,
    rho: Matrix,
) -> Matrix:
    """Apply truncated N-level spatialModeFlip0 dephasing channel matching Lean `spatialDephaseMap`."""
    if t < 0.0:
        raise ValueError(f"t must be non-negative, got {t}")
    n = len(rho)
    if n < 2:
        raise ValueError(f"Truncated l2 dimension must be >= 2, got {n}")
    gamma = spatial_collapse_rate(p)
    q = 0.5 * (1.0 + math.exp(-gamma * t))
    z0 = mat_identity(n)
    z0[0][0] = -1.0 + 0j
    flipped = mat_mul(mat_mul(z0, rho), z0)
    return mat_add(mat_scale(q, rho), mat_scale(1.0 - q, flipped))


def embed_site_operator(op_2x2: Matrix, site: int, n_qubits: int) -> Matrix:
    """Embed a single-qubit 2x2 operator onto `site` inside an n-qubit diamond net."""
    if not (0 <= site < n_qubits):
        raise ValueError(f"site {site} out of range for {n_qubits} qubits")
    eye = pauli_matrices()["I"]
    factors = [op_2x2 if s == site else eye for s in range(n_qubits)]
    return kron_all(factors)


def embed_region_operators(
    site_ops: dict[int, Matrix],
    n_qubits: int,
) -> Matrix:
    """Embed a product of local operators on disjoint sites in `site_ops` into n-qubit space."""
    eye = pauli_matrices()["I"]
    factors = [site_ops.get(s, eye) for s in range(n_qubits)]
    return kron_all(factors)


def kraus_apply(kraus_ops: Sequence[Matrix], rho: Matrix) -> Matrix:
    """Apply CPTP Kraus channel sum_k K_k rho K_k^dag."""
    dim = len(rho)
    acc = mat_zero(dim)
    for k in kraus_ops:
        acc = mat_add(acc, mat_mul(mat_mul(k, rho), mat_dagger(k)))
    return acc


def kraus_adjoint(kraus_ops: Sequence[Matrix], obs: Matrix) -> Matrix:
    """Heisenberg adjoint sum_k K_k^dag obs K_k."""
    dim = len(obs)
    acc = mat_zero(dim)
    for k in kraus_ops:
        acc = mat_add(acc, mat_mul(mat_mul(mat_dagger(k), obs), k))
    return acc


def kraus_completeness_error(kraus_ops: Sequence[Matrix]) -> float:
    """Return max|sum_k K_k^dag K_k - I|."""
    dim = len(kraus_ops[0])
    acc = mat_zero(dim)
    for k in kraus_ops:
        acc = mat_add(acc, mat_mul(mat_dagger(k), k))
    return mat_max_abs(mat_sub(acc, mat_identity(dim)))


def pure_ket_density(ket: Sequence[complex]) -> Matrix:
    """Construct |ket><ket| density matrix from normalized vector."""
    n = len(ket)
    return [[ket[i] * ket[j].conjugate() for j in range(n)] for i in range(n)]


def ghz_density_state(n_qubits: int) -> Matrix:
    """Construct n-qubit GHZ / Bell state (|0...0> + |1...1>) / sqrt(2)."""
    if n_qubits < 2:
        raise ValueError("Need at least 2 qubits for entangled Bell/GHZ state")
    dim = 1 << n_qubits
    ket = [0j] * dim
    inv_sqrt2 = 1.0 / math.sqrt(2.0)
    ket[0] = inv_sqrt2 + 0j
    ket[dim - 1] = inv_sqrt2 + 0j
    return pure_ket_density(ket)


def check_diamond_net_no_signaling(
    n_qubits: int,
    region_left: frozenset[int],
    region_right: frozenset[int],
    local_kraus_ops: Sequence[Matrix],
    obs_right: Matrix,
    rho: Matrix,
) -> dict[str, float | bool]:
    """Check spacelike disjointness, CPTP completeness, Heisenberg & expectation no-signaling."""
    disjoint = region_left.isdisjoint(region_right)
    tp_err = kraus_completeness_error(local_kraus_ops)
    max_comm = max(
        mat_max_abs(mat_commutator(k, obs_right))
        for k in local_kraus_ops
    )
    adj_b = kraus_adjoint(local_kraus_ops, obs_right)
    heis_err = mat_max_abs(mat_sub(adj_b, obs_right))
    rho_after = kraus_apply(local_kraus_ops, rho)
    exp_before = mat_trace(mat_mul(rho, obs_right))
    exp_after = mat_trace(mat_mul(rho_after, obs_right))
    sig_err = abs(exp_after - exp_before)
    return {
        "n_qubits": n_qubits,
        "spacelike_disjoint": disjoint,
        "tp_error": tp_err,
        "max_commutator": max_comm,
        "heisenberg_no_signaling_error": heis_err,
        "expectation_signaling_error": sig_err,
    }


def chsh_value_on_sites(
    rho: Matrix,
    site_a: int,
    site_b: int,
    n_qubits: int,
) -> float:
    """Evaluate Bell CHSH expectation Tr(rho * S_CHSH) across two spacelike qubit sites."""
    p = pauli_matrices()
    inv_sqrt2 = 1.0 / math.sqrt(2.0)
    a0 = embed_site_operator(p["Z"], site_a, n_qubits)
    a1 = embed_site_operator(p["X"], site_a, n_qubits)
    b0 = embed_site_operator(mat_scale(inv_sqrt2, mat_add(p["Z"], p["X"])), site_b, n_qubits)
    b1 = embed_site_operator(mat_scale(inv_sqrt2, mat_sub(p["Z"], p["X"])), site_b, n_qubits)
    s_chsh = mat_sub(
        mat_add(mat_add(mat_mul(a0, b0), mat_mul(a0, b1)), mat_mul(a1, b0)),
        mat_mul(a1, b1),
    )
    return mat_trace(mat_mul(rho, s_chsh)).real


def instantaneous_spacelike_collapse_wall(
    n_qubits: int,
    site_left: int,
    site_right: int,
) -> dict[str, float | bool]:
    """Failure wall: non-local spacelike collapse alters spacelike expectation, contradicting microcausality."""
    p = pauli_matrices()
    rho_bell = ghz_density_state(n_qubits)
    obs_right = embed_site_operator(p["Z"], site_right, n_qubits)
    exp_before = mat_trace(mat_mul(rho_bell, obs_right)).real

    # Non-local instantaneous spacelike collapse forcing site_right into |0><0| when site_left triggers
    ket_zero = [1.0 + 0j, 0j]
    proj_zero = pure_ket_density(ket_zero)
    eye = p["I"]
    factors = [proj_zero if s in (site_left, site_right) else eye for s in range(n_qubits)]
    rho_collapsed = kron_all(factors)
    exp_after = mat_trace(mat_mul(rho_collapsed, obs_right)).real
    delta = abs(exp_after - exp_before)
    return {
        "exp_before": exp_before,
        "exp_after": exp_after,
        "spacelike_signal_delta": delta,
        "violates_no_signaling": delta > 1e-9,
    }


def main() -> None:
    """Run direct Phase-1 summary checks for spatial CSL & relativistic microcausality."""
    scan = scan_csl_exclusion_space()
    p = SpatialCSLParams(lam=0.3, r_c=0.5, mass=2.0, hbar=1.0, dx=0.4)
    exact = csl_analytical_moments(p, 1.0, 0.4, 0.5, 3.0)
    rk4 = integrate_csl_moments_rk4(p, 1.0, 0.4, 0.5, 3.0, steps=1500)
    rk4_err = max(
        abs(rk4["var_x"] - exact["var_x"]),
        abs(rk4["cov_xp"] - exact["cov_xp"]),
        abs(rk4["var_p"] - exact["var_p"]),
    )
    pauli = pauli_matrices()
    rho2 = ghz_density_state(2)
    k_flip = [embed_site_operator(pauli["X"], 0, 2)]
    obs_r = embed_site_operator(pauli["Z"], 1, 2)
    ns2 = check_diamond_net_no_signaling(2, frozenset({0}), frozenset({1}), k_flip, obs_r, rho2)
    wall = instantaneous_spacelike_collapse_wall(2, 0, 1)
    if rk4_err >= 1e-9 or ns2["expectation_signaling_error"] >= 1e-12 or not wall["violates_no_signaling"]:
        raise RuntimeError("SpatialCSLMicrocausalityLab consistency check failed")
    print(
        f"SpatialCSLMicrocausalityLab PASS: grid={scan['total_points']} "
        f"counts={scan['counts']} | rk4_err={rk4_err:.2e} | "
        f"ns2_sig_err={ns2['expectation_signaling_error']:.2e} | "
        f"collapse_wall_delta={wall['spacelike_signal_delta']:.2f}"
    )


if __name__ == "__main__":
    main()
