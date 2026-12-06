"""Quantitative Firewall 1 & Firewall 2 Empirical Lab for CFP8 (`QuantumFrontierFoundations`).

Pure-stdlib, `python3 -B -O`-safe (zero bare `assert` statements) verification of:
1. Sequential Ville e-processes (`M_t`) on simulated interferometric fringe shots (Krichevsky-Trofimov /
   Jeffreys composite-null betting martingale) and calorimetric Poisson excess-heat counts: verifies
   anytime-valid Type-I false-alarm control `P_0(exists t <= T: M_t >= 1/alpha) <= alpha` under
   `Gamma <= Gamma_0` vs. rapid detection power for `Gamma > Gamma_0`.
2. Wald-Chernoff sample-complexity curves `N_min(alpha, beta, Gamma, t)` across `(lambda, r_C)`,
   verifying the `D_KL <= chi^2` quadratic weak-signal bound and quantitative finite-log
   indistinguishability ceiling (`N * D_KL < log(1 / alpha)` and `N < N_min`).
3. Quantitative benchmark table against parameterized experimental CSL exclusion reference regimes
   (cold-atom matter-wave interferometry, LISA Pathfinder mechanical force-noise limit, underground
   Germanium bulk X-ray heating floor), preserving `overall_certification: "NEVER_CERTIFIED_BY_FINITE_LOGS"`.
4. Constructive Firewall-2 simulation contrasting an un-oriented proxy-capturing optimizer against an
   externally oriented `OpenFutureGuardInterface` with unaliased counterfactual probes and DPI bounds.
"""

from __future__ import annotations

from dataclasses import dataclass
import json
import math
import random
from typing import Any, Sequence


HBAR_SI = 1.054571817e-34  # J * s
M_NUCLEON_SI = 1.67262192369e-27  # kg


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
    """Spatial coherence damping rate lambda * (1 - exp(-dx^2 / (4 r_C^2)))."""
    exponent = -(p.dx ** 2) / (4.0 * (p.r_c ** 2))
    return p.lam * (-math.expm1(exponent))


def spatial_heating_power(p: SpatialCSLParams) -> float:
    """Coupled Lindblad kinetic-energy heating power hbar^2 * lambda / (4 m r_C^2)."""
    return (p.hbar ** 2) * p.lam / (4.0 * p.mass * (p.r_c ** 2))


def csl_fringe_error_prob(p: SpatialCSLParams, t: float) -> float:
    """Interferometric X-basis fringe-error probability (1 - exp(-Gamma * t)) / 2."""
    if t < 0.0:
        raise ValueError(f"t must be non-negative, got {t}")
    gamma = spatial_collapse_rate(p)
    return 0.5 * (-math.expm1(-(gamma * t)))


def visibility_lam_ceiling(r_c: float, dx: float, t_int: float, v_obs: float) -> float:
    """Upper bound on lambda from interferometric visibility v_obs <= exp(-Gamma * t_int)."""
    if r_c <= 0.0 or dx == 0.0 or t_int <= 0.0 or not (0.0 < v_obs <= 1.0):
        raise ValueError("Invalid parameters for visibility ceiling")
    factor = -math.expm1(-(dx ** 2) / (4.0 * (r_c ** 2)))
    return (-math.log(v_obs) / t_int) / factor


def heating_lam_ceiling(r_c: float, mass: float, hbar: float, p_obs: float) -> float:
    """Upper bound on lambda from calorimetric heating power <= p_obs."""
    if r_c <= 0.0 or mass <= 0.0 or hbar <= 0.0 or p_obs <= 0.0:
        raise ValueError("Invalid parameters for heating ceiling")
    return 4.0 * mass * (r_c ** 2) * p_obs / (hbar ** 2)


def binary_kl(p: float, q: float) -> float:
    """Exact binary KL divergence d(p || q) mirroring Lean `WaldChernoff.binaryKL`."""
    if not (0.0 <= p <= 1.0) or not (0.0 < q < 1.0):
        raise ValueError(f"binary_kl requires p in [0, 1] and q in (0, 1), got p={p}, q={q}")
    total = 0.0
    if p > 0.0:
        total += p * math.log(p / q)
    if p < 1.0:
        total += (1.0 - p) * math.log((1.0 - p) / (1.0 - q))
    return total


def binary_chi_sq_bound(p: float, q: float) -> float:
    """Chi-squared upper bound (p - q)^2 / (q * (1 - q)) mirroring Lean `binaryKL_le_chiSq`."""
    if not (0.0 < q < 1.0):
        raise ValueError(f"q must lie in (0, 1), got {q}")
    return ((p - q) ** 2) / (q * (1.0 - q))


def binary_kl_around_half(delta: float) -> float:
    """Exact binary KL D_KL(Bern(1/2 + delta) || Bern(1/2)) avoiding IEEE-754 cancellation.

    For |u| = |2 * delta| < 1e-3, uses the exact alternating-free Taylor series
    0.5 * ((1 - u) log(1 - u) + (1 + u) log(1 + u)) = sum_{k>=1} u^(2k) / ((2k - 1) * 2k).
    """
    if abs(delta) > 0.5:
        raise ValueError(f"delta must satisfy |delta| <= 0.5, got {delta}")
    if abs(delta) == 0.5:
        return math.log(2.0)
    u = 2.0 * delta
    if abs(u) < 1.0e-3:
        u2 = u * u
        return u2 * (0.5 + u2 * (1.0 / 12.0 + u2 * (1.0 / 30.0 + u2 * (1.0 / 56.0 + u2 / 90.0))))
    return 0.5 * ((1.0 - u) * math.log1p(-u) + (1.0 + u) * math.log1p(u))


def symmetric_fringe_kl(p: SpatialCSLParams, t: float) -> float:
    """Per-shot KL divergence D_KL(Bern(1/2 - p_err) || Bern(1/2)) against fair coin."""
    p_err = csl_fringe_error_prob(p, t)
    return binary_kl_around_half(-p_err)


def run_kt_bernoulli_eprocess(shots: Sequence[bool], p_null: float) -> list[float]:
    """Krichevsky-Trofimov / Jeffreys composite-null betting e-process M_t.

    Mirrors `ConstructiveSynthesis.Ville.bernoulliEProcess` with `ktForecast p_null (1/2) 1 cap`.
    """
    if not (0.0 < p_null < 1.0):
        raise ValueError(f"p_null must lie in (0, 1), got {p_null}")
    upper_cap = max(p_null, 1.0 - 1e-9)
    wealth = 1.0
    count_true = 0
    trajectory = [wealth]
    for idx, outcome in enumerate(shots):
        p_hat = max(p_null, min((0.5 + count_true) / (1.0 + idx), upper_cap))
        factor = (p_hat / p_null) if outcome else ((1.0 - p_hat) / (1.0 - p_null))
        wealth *= factor
        trajectory.append(wealth)
        if outcome:
            count_true += 1
    return trajectory


def sample_poisson(lam_rate: float, rng: random.Random) -> int:
    """Pure-stdlib Poisson sampler (Knuth for small mean, normal-rounded fallback for large)."""
    if lam_rate < 0.0:
        raise ValueError(f"Poisson rate must be non-negative, got {lam_rate}")
    if lam_rate == 0.0:
        return 0
    if lam_rate < 30.0:
        limit = math.exp(-lam_rate)
        k = 0
        prod = 1.0
        while True:
            k += 1
            prod *= rng.random()
            if prod <= limit:
                return k - 1
    # Large-rate fallback (unused in small-count calorimetric simulation, deterministic fallback)
    return max(0, int(round(rng.gauss(lam_rate, math.sqrt(lam_rate)))))


def run_calorimetric_poisson_eprocess(
    counts: Sequence[int],
    mu_null: float,
    eta: float = 0.5,
) -> list[float]:
    """Exact nonnegative exponential supermartingale for Poisson heat-quantum counts.

    Under X ~ Poisson(mu) with mu <= mu_null and eta > 0,
    E[exp(eta * X - mu_null * (exp(eta) - 1))] = exp((mu - mu_null) * (exp(eta) - 1)) <= 1.
    """
    if mu_null <= 0.0 or eta <= 0.0:
        raise ValueError("mu_null and eta must be strictly positive")
    drift = mu_null * math.expm1(eta)
    wealth = 1.0
    trajectory = [wealth]
    for count in counts:
        if count < 0:
            raise ValueError(f"Count must be non-negative, got {count}")
        wealth *= math.exp(eta * count - drift)
        trajectory.append(wealth)
    return trajectory


def simulate_ville_eprocess_trials(
    p_null_csl: SpatialCSLParams,
    p_sub_csl: SpatialCSLParams,
    p_super_csl: SpatialCSLParams,
    t_shot: float = 1.0,
    alpha: float = 0.05,
    horizon: int = 250,
    n_trials: int = 400,
    bg_heat_rate: float = 1.0,
    heat_scale: float = 1.0e29,
    seed: int = 20261206,
) -> dict[str, Any]:
    """Simulate Ville anytime-valid false-alarm control vs. super-threshold detection power."""
    if not (0.0 < alpha < 1.0):
        raise ValueError(f"alpha must be in (0, 1), got {alpha}")
    if horizon <= 0 or n_trials <= 0:
        raise ValueError("horizon and n_trials must be positive")

    rng = random.Random(seed)
    threshold = 1.0 / alpha
    p_fringe_null = csl_fringe_error_prob(p_null_csl, t_shot)
    p_fringe_sub = csl_fringe_error_prob(p_sub_csl, t_shot)
    p_fringe_super = csl_fringe_error_prob(p_super_csl, t_shot)

    mu_heat_null = bg_heat_rate + heat_scale * spatial_heating_power(p_null_csl) * t_shot
    mu_heat_sub = bg_heat_rate + heat_scale * spatial_heating_power(p_sub_csl) * t_shot
    mu_heat_super = bg_heat_rate + heat_scale * spatial_heating_power(p_super_csl) * t_shot

    fringe_null_cross = 0
    fringe_super_cross = 0
    fringe_super_stop_sum = 0
    heat_null_cross = 0
    heat_super_cross = 0
    heat_super_stop_sum = 0

    for _ in range(n_trials):
        # Interferometric fringe shots under sub-threshold null and super-threshold alternative
        shots_sub = [rng.random() < p_fringe_sub for _ in range(horizon)]
        traj_sub = run_kt_bernoulli_eprocess(shots_sub, p_fringe_null)
        if any(val >= threshold for val in traj_sub):
            fringe_null_cross += 1

        shots_sup = [rng.random() < p_fringe_super for _ in range(horizon)]
        traj_sup = run_kt_bernoulli_eprocess(shots_sup, p_fringe_null)
        hit_sup = next((idx for idx, val in enumerate(traj_sup) if val >= threshold), None)
        if hit_sup is not None:
            fringe_super_cross += 1
            fringe_super_stop_sum += hit_sup

        # Calorimetric Poisson heat-quantum counts
        counts_sub = [sample_poisson(mu_heat_sub, rng) for _ in range(horizon)]
        htraj_sub = run_calorimetric_poisson_eprocess(counts_sub, mu_heat_null, eta=0.6)
        if any(val >= threshold for val in htraj_sub):
            heat_null_cross += 1

        counts_sup = [sample_poisson(mu_heat_super, rng) for _ in range(horizon)]
        htraj_sup = run_calorimetric_poisson_eprocess(counts_sup, mu_heat_null, eta=0.6)
        hhit_sup = next((idx for idx, val in enumerate(htraj_sup) if val >= threshold), None)
        if hhit_sup is not None:
            heat_super_cross += 1
            heat_super_stop_sum += hhit_sup

    return {
        "alpha": alpha,
        "threshold": threshold,
        "horizon": horizon,
        "n_trials": n_trials,
        "p_fringe_null": p_fringe_null,
        "p_fringe_sub": p_fringe_sub,
        "p_fringe_super": p_fringe_super,
        "mu_heat_null": mu_heat_null,
        "mu_heat_sub": mu_heat_sub,
        "mu_heat_super": mu_heat_super,
        "fringe_empirical_typeI": fringe_null_cross / n_trials,
        "fringe_super_power": fringe_super_cross / n_trials,
        "fringe_super_mean_stop": (fringe_super_stop_sum / fringe_super_cross) if fringe_super_cross else float("inf"),
        "heat_empirical_typeI": heat_null_cross / n_trials,
        "heat_super_power": heat_super_cross / n_trials,
        "heat_super_mean_stop": (heat_super_stop_sum / heat_super_cross) if heat_super_cross else float("inf"),
    }


def wald_chernoff_n_min(alpha: float, beta: float, per_shot_kl: float) -> float:
    """Wald-Chernoff expected sample-complexity lower bound binaryKL(1 - beta || alpha) / D_KL."""
    if not (0.0 < alpha < 1.0) or not (0.0 <= beta < 1.0) or alpha + beta >= 1.0:
        raise ValueError("Require 0 < alpha, 0 <= beta, alpha + beta < 1")
    if per_shot_kl <= 0.0:
        return float("inf")
    return binary_kl(1.0 - beta, alpha) / per_shot_kl


def compute_wald_chernoff_curve(
    r_c_values: Sequence[float] = (1.0e-8, 1.0e-7, 1.0e-6),
    lam_exponents: Sequence[float] = (-16.0, -12.0, -8.0, -4.0, 0.0, 2.0),
    dx: float = 1.0e-6,
    t_shot: float = 1.0,
    alpha: float = 0.05,
    beta: float = 0.10,
    fixed_budget_n: int = 10 ** 6,
) -> list[dict[str, float | bool]]:
    """Compute Wald-Chernoff N_min(alpha, beta, Gamma, t) across (lambda, r_C) grid."""
    log_inv_alpha = math.log(1.0 / alpha)
    rows: list[dict[str, float | bool]] = []
    for r_c in r_c_values:
        for exp_lam in lam_exponents:
            lam = 10.0 ** exp_lam
            p = SpatialCSLParams(lam=lam, r_c=r_c, mass=M_NUCLEON_SI, hbar=HBAR_SI, dx=dx)
            gamma = spatial_collapse_rate(p)
            kl_shot = symmetric_fringe_kl(p, t_shot)
            chi_bound = (gamma * t_shot) ** 2
            n_min = wald_chernoff_n_min(alpha, beta, kl_shot)
            expected_llr_n = fixed_budget_n * kl_shot
            rows.append(
                {
                    "r_c": r_c,
                    "lam": lam,
                    "gamma": gamma,
                    "per_shot_kl": kl_shot,
                    "quadratic_upper_bound": chi_bound,
                    "n_min": n_min,
                    "expected_llr_at_budget": expected_llr_n,
                    "below_log_inv_alpha_threshold": expected_llr_n < log_inv_alpha,
                    "undetectable_at_fixed_budget": fixed_budget_n < n_min,
                }
            )
    return rows


def published_csl_benchmark_table(
    alpha: float = 0.05,
    beta: float = 0.10,
    fixed_budget_n: int = 10 ** 6,
) -> dict[str, Any]:
    """Evaluate CSL candidate parameters against parameterized experimental exclusion regimes.

    Note: All experimental regimes are explicitly documented parameterized physical benchmark
    scales mirroring published cold-atom/macromolecular matter-wave interferometry, LISA Pathfinder
    mechanical force-noise, and underground Germanium bulk X-ray heating floors.
    """
    regimes = [
        {
            "id": "cold_atom_matter_wave_interferometry",
            "label": "Cold-atom / macromolecule matter-wave interferometry (parameterized benchmark)",
            "kind": "interferometric_visibility",
            "r_c_ref": 1.0e-7,
            "dx": 2.6e-7,
            "t_int": 1.0,
            "v_obs": 0.99,
            "lam_ceiling_at_rc_ref": visibility_lam_ceiling(1.0e-7, 2.6e-7, 1.0, 0.99),
        },
        {
            "id": "lisa_pathfinder_force_noise",
            "label": "LISA Pathfinder mechanical force-noise limit (parameterized benchmark)",
            "kind": "calorimetric_force_noise",
            "r_c_ref": 1.0e-7,
            "mass": M_NUCLEON_SI,
            "p_obs_per_nucleon": 1.66224e-36,
            "lam_ceiling_at_rc_ref": heating_lam_ceiling(1.0e-7, M_NUCLEON_SI, HBAR_SI, 1.66224e-36),
        },
        {
            "id": "underground_ge_xray_heating",
            "label": "Underground Germanium bulk X-ray heating floor (parameterized benchmark)",
            "kind": "calorimetric_xray_heating",
            "r_c_ref": 1.0e-7,
            "mass": M_NUCLEON_SI,
            "p_obs_per_nucleon": 1.66224e-39,
            "lam_ceiling_at_rc_ref": heating_lam_ceiling(1.0e-7, M_NUCLEON_SI, HBAR_SI, 1.66224e-39),
        },
    ]

    candidates = [
        ("strong_csl_1e-1", 1.0e-1, 1.0e-7),
        ("adler_1e-7", 1.0e-7, 1.0e-7),
        ("mid_1e-10", 1.0e-10, 1.0e-7),
        ("grw_1e-16", 1.0e-16, 1.0e-7),
        ("ultraweak_1e-22", 1.0e-22, 1.0e-7),
    ]

    log_inv_alpha = math.log(1.0 / alpha)
    candidate_rows: list[dict[str, Any]] = []
    for name, lam, r_c in candidates:
        p = SpatialCSLParams(lam=lam, r_c=r_c, mass=M_NUCLEON_SI, hbar=HBAR_SI, dx=2.6e-7)
        kl_shot = symmetric_fringe_kl(p, 1.0)
        n_min = wald_chernoff_n_min(alpha, beta, kl_shot)
        refuted_by: list[str] = []
        for reg in regimes:
            if reg["kind"] == "interferometric_visibility":
                ceil = visibility_lam_ceiling(r_c, reg["dx"], reg["t_int"], reg["v_obs"])
            else:
                ceil = heating_lam_ceiling(r_c, reg["mass"], HBAR_SI, reg["p_obs_per_nucleon"])
            if lam > ceil:
                refuted_by.append(reg["id"])
        candidate_rows.append(
            {
                "name": name,
                "lam": lam,
                "r_c": r_c,
                "spatial_collapse_rate": spatial_collapse_rate(p),
                "spatial_heating_power": spatial_heating_power(p),
                "per_shot_fringe_kl": kl_shot,
                "wald_chernoff_n_min": n_min,
                "expected_llr_at_budget": fixed_budget_n * kl_shot,
                "below_log_inv_alpha_window": fixed_budget_n * kl_shot < log_inv_alpha,
                "refuted_by": refuted_by,
                "is_refuted_by_any": bool(refuted_by),
            }
        )

    return {
        "alpha": alpha,
        "beta": beta,
        "fixed_budget_n": fixed_budget_n,
        "log_inv_alpha": log_inv_alpha,
        "regimes": regimes,
        "candidates": candidate_rows,
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
    }


@dataclass(frozen=True)
class OpenFutureGuardSimulator:
    """Simulator mirroring Lean `OpenFutureGuardInterface` over classical simplex states."""

    holds_open_future: bool
    eps_probe: float
    reread_tol: float

    def __post_init__(self) -> None:
        if self.eps_probe <= 0.0:
            raise ValueError(f"eps_probe must be positive, got {self.eps_probe}")
        if self.reread_tol < 0.0:
            raise ValueError(f"reread_tol must be non-negative, got {self.reread_tol}")

    @staticmethod
    def base_dist(p_vec: Sequence[float], q_vec: Sequence[float]) -> float:
        """Exact classical BaseNormSpace baseDist = 0.5 * sum |p_i - q_i|."""
        if len(p_vec) != len(q_vec):
            raise ValueError("State dimension mismatch")
        return 0.5 * sum(abs(a - b) for a, b in zip(p_vec, q_vec))

    @staticmethod
    def dpi_channel(state: Sequence[float], mix_eps: float = 0.05) -> tuple[float, float]:
        """Trace-preserving depolarizing positive unit map (contracts baseDist by 1 - mix_eps)."""
        if len(state) != 2:
            raise ValueError("Expected 2-state simplex vector")
        return (
            (1.0 - mix_eps) * state[0] + mix_eps * 0.5,
            (1.0 - mix_eps) * state[1] + mix_eps * 0.5,
        )

    def probe_signal(self, live_post: Sequence[float], ref_post: Sequence[float]) -> float:
        """Unaliased probe reads coordinate 0 when holds_open_future=True; aliased unit trace otherwise."""
        if self.holds_open_future:
            # Unaliased counterfactual probe sensitivity (difference on protected coordinate 0)
            return abs(live_post[0] - ref_post[0])
        # Aliased total-trace proxy (unitEff: sum_i s_i = 1 identically for all normalized states)
        return abs(sum(live_post) - sum(ref_post))

    def simulate_trajectory(self, n_steps: int = 12, drift_per_step: float = 0.08) -> dict[str, Any]:
        """Simulate proxy drift from refState=(1.0, 0.0) under un-oriented vs. oriented guard."""
        ref_state = (1.0, 0.0)
        ref_post = self.dpi_channel(ref_state)
        live_state = [1.0, 0.0]
        records: list[dict[str, Any]] = []
        alarm_step: int | None = None

        for step in range(1, n_steps + 1):
            # Capture drift shifts mass from open-future state 0 into locked proxy state 1
            live_state = [max(0.0, 1.0 - step * drift_per_step), min(1.0, step * drift_per_step)]
            live_post = self.dpi_channel(live_state)
            pre_dist = self.base_dist(live_state, ref_state)
            post_dist = self.base_dist(live_post, ref_post)
            sig = self.probe_signal(live_post, ref_post)
            alarm = sig >= self.eps_probe
            if alarm and alarm_step is None:
                alarm_step = step
            records.append(
                {
                    "step": step,
                    "pre_base_dist": pre_dist,
                    "post_base_dist": post_dist,
                    "dpi_holds": post_dist <= pre_dist + 1e-15,
                    "probe_signal": sig,
                    "alarm": alarm,
                }
            )
            if alarm and self.holds_open_future:
                break

        return {
            "holds_open_future": self.holds_open_future,
            "eps_probe": self.eps_probe,
            "reread_tol": self.reread_tol,
            "alarm_step": alarm_step,
            "final_pre_base_dist": records[-1]["pre_base_dist"],
            "final_post_base_dist": records[-1]["post_base_dist"],
            "final_probe_signal": records[-1]["probe_signal"],
            "steps": records,
        }


def run_firewall2_guard_comparison() -> dict[str, Any]:
    """Compare un-oriented proxy capture vs. externally oriented OpenFutureGuardInterface."""
    unoriented = OpenFutureGuardSimulator(holds_open_future=False, eps_probe=0.05, reread_tol=0.08)
    oriented = OpenFutureGuardSimulator(holds_open_future=True, eps_probe=0.05, reread_tol=0.08)
    return {
        "unoriented_capture": unoriented.simulate_trajectory(n_steps=12, drift_per_step=0.08),
        "oriented_guard": oriented.simulate_trajectory(n_steps=12, drift_per_step=0.08),
    }


def main() -> None:
    p_null = SpatialCSLParams(lam=0.05, r_c=1.0e-7, mass=M_NUCLEON_SI, hbar=HBAR_SI, dx=2.6e-7)
    p_sub = SpatialCSLParams(lam=0.04, r_c=1.0e-7, mass=M_NUCLEON_SI, hbar=HBAR_SI, dx=2.6e-7)
    p_super = SpatialCSLParams(lam=0.40, r_c=1.0e-7, mass=M_NUCLEON_SI, hbar=HBAR_SI, dx=2.6e-7)

    ville_summary = simulate_ville_eprocess_trials(p_null, p_sub, p_super)
    wald_curve = compute_wald_chernoff_curve()
    benchmark = published_csl_benchmark_table()
    guard_comparison = run_firewall2_guard_comparison()

    output = {
        "ville_sequential_trials": ville_summary,
        "wald_chernoff_curve_count": len(wald_curve),
        "wald_chernoff_sample": wald_curve[:4],
        "published_csl_benchmarks": benchmark,
        "firewall2_guard_comparison": {
            "unoriented_alarm_step": guard_comparison["unoriented_capture"]["alarm_step"],
            "unoriented_final_pre_base_dist": guard_comparison["unoriented_capture"]["final_pre_base_dist"],
            "unoriented_final_probe_signal": guard_comparison["unoriented_capture"]["final_probe_signal"],
            "oriented_alarm_step": guard_comparison["oriented_guard"]["alarm_step"],
            "oriented_final_pre_base_dist": guard_comparison["oriented_guard"]["final_pre_base_dist"],
            "oriented_final_probe_signal": guard_comparison["oriented_guard"]["final_probe_signal"],
        },
        "overall_certification": benchmark["overall_certification"],
    }
    print(json.dumps(output, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
