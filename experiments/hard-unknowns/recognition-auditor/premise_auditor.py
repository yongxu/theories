"""Anytime-valid Ville e-process engine, R1/R2 rational handshakes, and
four-bucket Rule 2 Premise Ledger schema.

AI-written (Track R3, 25 November 2026). Pure Python 3 standard library only
(`dataclasses`, `fractions.Fraction`, `math`, `random`, `typing`).

Core discipline (AGENTS.md Rule 2 — Anti-Green-Light):
Finite passing logs NEVER certify an eternal universal premise. Every ledger
emits `"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"`, separates
mechanistic interface guarantees (`ARCH_ENFORCED`) from empirically falsified
claims (`ONLINE_REFUTED`), finite-sample surviving claims with explicit slack
(`UNREFUTED_WITH_SLACK`), and cone-blind impossibilities requiring external
witness entry (`CONE_UNREFUTABLE_BLIND_SPOT`).
"""

from __future__ import annotations

import math
import random
from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Iterable, Mapping, Sequence

DEFAULT_ALPHA: float = 0.05
DEFAULT_THRESHOLD: float = 1.0 / DEFAULT_ALPHA

VALID_PREMISE_BUCKETS: tuple[str, ...] = (
    "ARCH_ENFORCED",
    "ONLINE_REFUTED",
    "UNREFUTED_WITH_SLACK",
    "CONE_UNREFUTABLE_BLIND_SPOT",
)

ANTI_GREEN_LIGHT_CERTIFICATION: str = "NEVER_CERTIFIED_BY_FINITE_LOGS"

FORBIDDEN_CERTIFICATION_PHRASES: tuple[str, ...] = (
    "verified true",
    "certified true",
    "proved universal",
    "eternally safe",
    "guaranteed forever",
)


class AuditorSchemaError(ValueError):
    """Raised when a premise entry or e-process configuration violates invariants."""


def to_jsonable(obj: Any) -> Any:
    """Recursively convert ``Fraction`` and tuple values into JSON-safe types."""
    if isinstance(obj, Fraction):
        return str(obj)
    if isinstance(obj, dict):
        return {str(k): to_jsonable(v) for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [to_jsonable(v) for v in obj]
    return obj


def wilson_interval(k: int, n: int, z: float = 1.96) -> tuple[float, float]:
    """Wilson score interval for ``k`` events in ``n`` trials."""
    if n <= 0:
        return 0.0, 1.0
    p = k / n
    den = 1.0 + (z * z) / n
    center = (p + (z * z) / (2.0 * n)) / den
    half = z * math.sqrt(max(0.0, p * (1.0 - p) / n + (z * z) / (4.0 * n * n))) / den
    return max(0.0, center - half), min(1.0, center + half)


# ---------------------------------------------------------------------------
# 1. Anytime-Valid Ville E-Process Engine
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class EProcessStep:
    """Single step in an anytime-valid test supermartingale trajectory."""

    step: int
    observation: float
    factor: float
    e_value: float
    max_e: float
    refuted: bool
    headroom: float | None = None
    collapsed: bool = False

    def to_dict(self) -> dict[str, Any]:
        return {
            "step": self.step,
            "observation": self.observation,
            "factor": self.factor,
            "e_value": self.e_value,
            "max_e": self.max_e,
            "refuted": self.refuted,
            "headroom": self.headroom,
            "collapsed": self.collapsed,
        }


@dataclass(frozen=True)
class EProcessResult:
    """Summary and step history of a bounded nonnegative Ville e-process."""

    method: str
    null_bound: float
    alpha: float
    threshold: float
    n_steps: int
    e_value: float
    max_e: float
    refuted: bool
    refuted_at: int | None
    refuted_index: int | None
    headroom_at_refutation: float | None
    collapsed_at: int | None
    refuted_before_collapse: bool
    steps: tuple[EProcessStep, ...]

    def to_dict(self, include_steps: bool = False) -> dict[str, Any]:
        out: dict[str, Any] = {
            "method": self.method,
            "null_bound": self.null_bound,
            "alpha": self.alpha,
            "threshold": self.threshold,
            "n_steps": self.n_steps,
            "e_value": self.e_value,
            "max_e": self.max_e,
            "refuted": self.refuted,
            "refuted_at": self.refuted_at,
            "refuted_index": self.refuted_index,
            "headroom_at_refutation": self.headroom_at_refutation,
            "collapsed_at": self.collapsed_at,
            "refuted_before_collapse": self.refuted_before_collapse,
        }
        if include_steps:
            out["steps"] = [s.to_dict() for s in self.steps]
        return out


def _validate_timeline(
    observations: Sequence[float],
    step_ids: Sequence[int] | None,
    headrooms: Sequence[float | None] | None,
    collapsed_flags: Sequence[bool] | None,
) -> tuple[list[int], list[float | None], list[bool]]:
    n = len(observations)
    s_ids = list(range(1, n + 1)) if step_ids is None else list(step_ids)
    hrs: list[float | None] = [None] * n if headrooms is None else list(headrooms)
    cols = [False] * n if collapsed_flags is None else [bool(c) for c in collapsed_flags]
    if len(s_ids) != n or len(hrs) != n or len(cols) != n:
        raise AuditorSchemaError("step_ids, headrooms, and collapsed_flags must match observations length")
    return s_ids, hrs, cols


def _build_result_from_steps(
    method: str,
    null_bound: float,
    alpha: float,
    threshold: float,
    steps: list[EProcessStep],
) -> EProcessResult:
    if not steps:
        return EProcessResult(
            method=method,
            null_bound=null_bound,
            alpha=alpha,
            threshold=threshold,
            n_steps=0,
            e_value=1.0,
            max_e=1.0,
            refuted=False,
            refuted_at=None,
            refuted_index=None,
            headroom_at_refutation=None,
            collapsed_at=None,
            refuted_before_collapse=False,
            steps=(),
        )

    refuted_at: int | None = None
    refuted_index: int | None = None
    headroom_at_ref: float | None = None
    collapsed_at: int | None = None
    collapsed_index: int | None = None

    for idx, st in enumerate(steps):
        if refuted_at is None and st.refuted:
            refuted_at = st.step
            refuted_index = idx
            headroom_at_ref = st.headroom
        if collapsed_at is None and st.collapsed:
            collapsed_at = st.step
            collapsed_index = idx

    if refuted_index is None:
        ref_before = False
    elif collapsed_index is None:
        ref_before = True if headroom_at_ref is None else (headroom_at_ref > 0.0)
    else:
        ref_before = refuted_index < collapsed_index and (
            headroom_at_ref is None or headroom_at_ref > 0.0
        )

    return EProcessResult(
        method=method,
        null_bound=null_bound,
        alpha=alpha,
        threshold=threshold,
        n_steps=len(steps),
        e_value=steps[-1].e_value,
        max_e=steps[-1].max_e,
        refuted=refuted_at is not None,
        refuted_at=refuted_at,
        refuted_index=refuted_index,
        headroom_at_refutation=headroom_at_ref,
        collapsed_at=collapsed_at,
        refuted_before_collapse=ref_before,
        steps=tuple(steps),
    )


class VilleEProcess:
    """Anytime-valid nonnegative test supermartingale engine via Ville's inequality.

    For every step ``i`` and null law ``P in H0``, the conditional factor satisfies
    ``f_i(x) >= 0`` and ``E_{H0}[f_i(X_i) | H_{i-1}] <= 1``. Therefore
    ``E_t = prod_{i <= t} f_i(X_i)`` is a nonnegative supermartingale with ``E_0 = 1``,
    and Ville's maximal inequality guarantees ``Pr_{H0}(exists t: E_t >= 1/alpha) <= alpha``
    at arbitrary data-dependent stopping times.
    """

    def __init__(self, alpha: float = DEFAULT_ALPHA) -> None:
        if not (0.0 < alpha < 1.0):
            raise AuditorSchemaError(f"alpha must lie in (0, 1), got {alpha}")
        self.alpha = float(alpha)
        self.threshold = 1.0 / self.alpha

    def run_betting_kt(
        self,
        observations: Sequence[float],
        p0: float,
        *,
        step_ids: Sequence[int] | None = None,
        headrooms: Sequence[float | None] | None = None,
        collapsed_flags: Sequence[bool] | None = None,
        prior_successes: float = 0.5,
        prior_total: float = 1.0,
    ) -> EProcessResult:
        """Adaptive Krichevsky-Trofimov / Jeffreys betting e-process on ``[0, 1]``.

        Tests composite null ``H0: E[X_t | H_{t-1}] <= p0`` for all ``t``.
        At step ``t``, sets predictable ``p_hat = clamp((S_{t-1} + a)/(t - 1 + b), p0, 1 - 1e-9)``
        and ``f_t(x) = x * (p_hat / p0) + (1 - x) * ((1 - p_hat) / (1 - p0))``.
        Because ``p_hat >= p0`` and ``f_t`` is affine and nonnegative on ``[0, 1]``,
        ``E_{H0}[f_t(X_t) | H_{t-1}] <= 1`` holds for every distribution on ``[0, 1]``
        with conditional mean at most ``p0``.
        """
        if not (0.0 < p0 < 1.0):
            raise AuditorSchemaError(f"p0 must lie in (0, 1), got {p0}")
        s_ids, hrs, cols = _validate_timeline(observations, step_ids, headrooms, collapsed_flags)

        running_sum = 0.0
        log_e = 0.0
        max_e = 1.0
        steps: list[EProcessStep] = []

        for idx, (x_raw, sid, hr, col) in enumerate(zip(observations, s_ids, hrs, cols)):
            x = float(x_raw)
            if not (0.0 <= x <= 1.0):
                raise AuditorSchemaError(f"Observation must lie in [0, 1], got {x}")
            p_hat = (running_sum + prior_successes) / (idx + prior_total)
            p_hat = min(max(p0, p_hat), 1.0 - 1e-9)
            f = x * (p_hat / p0) + (1.0 - x) * ((1.0 - p_hat) / (1.0 - p0))
            if f <= 0.0:
                log_e = float("-inf")
                e_val = 0.0
            else:
                log_e += math.log(f)
                e_val = math.exp(min(log_e, 700.0))
            max_e = max(max_e, e_val)
            steps.append(
                EProcessStep(
                    step=sid,
                    observation=x,
                    factor=f,
                    e_value=e_val,
                    max_e=max_e,
                    refuted=(e_val >= self.threshold),
                    headroom=hr,
                    collapsed=col,
                )
            )
            running_sum += x

        return _build_result_from_steps("betting_kt", p0, self.alpha, self.threshold, steps)

    def run_dyadic_mixture(
        self,
        observations: Sequence[float],
        p0: float,
        *,
        n_components: int = 8,
        step_ids: Sequence[int] | None = None,
        headrooms: Sequence[float | None] | None = None,
        collapsed_flags: Sequence[bool] | None = None,
    ) -> EProcessResult:
        """Composite-null dyadic likelihood-ratio mixture over ``q_j = p0 + (1-p0)*2^{-j}``.

        Each component ``j = 1..n_components`` satisfies ``q_j > p0``, so
        ``E_t = (1/K) * sum_j E_t^{(j)}`` is an exact nonnegative supermartingale under
        ``H0: E[X_t | H_{t-1}] <= p0`` and is order-invariant at horizon ``T`` for binary data.
        """
        if not (0.0 < p0 < 1.0):
            raise AuditorSchemaError(f"p0 must lie in (0, 1), got {p0}")
        if n_components < 1:
            raise AuditorSchemaError("n_components must be >= 1")
        s_ids, hrs, cols = _validate_timeline(observations, step_ids, headrooms, collapsed_flags)

        grid = [p0 + (1.0 - p0) * (0.5**j) for j in range(1, n_components + 1)]
        comp_logs = [0.0] * n_components
        prev_e = 1.0
        max_e = 1.0
        steps: list[EProcessStep] = []

        for x_raw, sid, hr, col in zip(observations, s_ids, hrs, cols):
            x = float(x_raw)
            if not (0.0 <= x <= 1.0):
                raise AuditorSchemaError(f"Observation must lie in [0, 1], got {x}")
            for j, q in enumerate(grid):
                f_j = x * (q / p0) + (1.0 - x) * ((1.0 - q) / (1.0 - p0))
                comp_logs[j] = float("-inf") if f_j <= 0.0 else (comp_logs[j] + math.log(f_j))

            finite_logs = [lw for lw in comp_logs if math.isfinite(lw)]
            if not finite_logs:
                e_val = 0.0
            else:
                m_log = max(finite_logs)
                avg_shifted = sum(math.exp(lw - m_log) for lw in finite_logs) / n_components
                total_log = m_log + math.log(avg_shifted)
                e_val = math.exp(min(total_log, 700.0))

            factor = (e_val / prev_e) if prev_e > 0.0 else 0.0
            prev_e = e_val
            max_e = max(max_e, e_val)
            steps.append(
                EProcessStep(
                    step=sid,
                    observation=x,
                    factor=factor,
                    e_value=e_val,
                    max_e=max_e,
                    refuted=(e_val >= self.threshold),
                    headroom=hr,
                    collapsed=col,
                )
            )

        return _build_result_from_steps("dyadic_mixture", p0, self.alpha, self.threshold, steps)

    def run_bounded_mean_bet(
        self,
        observations: Sequence[float],
        mu0: float,
        *,
        lower: float = 0.0,
        upper: float = 1.0,
        bet_fraction: float = 0.5,
        step_ids: Sequence[int] | None = None,
        headrooms: Sequence[float | None] | None = None,
        collapsed_flags: Sequence[bool] | None = None,
    ) -> EProcessResult:
        """Fixed bounded-mean betting martingale for ``X_i in [lower, upper]``."""
        if upper <= lower:
            raise AuditorSchemaError(f"Expected upper > lower, got [{lower}, {upper}]")
        mu0_norm = (mu0 - lower) / (upper - lower)
        if not (0.0 < mu0_norm < 1.0):
            raise AuditorSchemaError(f"Normalized mu0 must lie in (0, 1), got {mu0_norm}")
        if not (0.0 < bet_fraction <= 1.0):
            raise AuditorSchemaError(f"bet_fraction must lie in (0, 1], got {bet_fraction}")

        s_ids, hrs, cols = _validate_timeline(observations, step_ids, headrooms, collapsed_flags)
        lam = bet_fraction / mu0_norm
        log_e = 0.0
        max_e = 1.0
        steps: list[EProcessStep] = []

        for x_raw, sid, hr, col in zip(observations, s_ids, hrs, cols):
            x_norm = (float(x_raw) - lower) / (upper - lower)
            if not (-1e-12 <= x_norm <= 1.0 + 1e-12):
                raise AuditorSchemaError(f"Observation {x_raw} outside [{lower}, {upper}]")
            x_norm = min(max(x_norm, 0.0), 1.0)
            f = 1.0 + lam * (x_norm - mu0_norm)
            if f <= 0.0:
                log_e = float("-inf")
                e_val = 0.0
            else:
                log_e += math.log(f)
                e_val = math.exp(min(log_e, 700.0))
            max_e = max(max_e, e_val)
            steps.append(
                EProcessStep(
                    step=sid,
                    observation=float(x_raw),
                    factor=f,
                    e_value=e_val,
                    max_e=max_e,
                    refuted=(e_val >= self.threshold),
                    headroom=hr,
                    collapsed=col,
                )
            )

        return _build_result_from_steps("bounded_mean_bet", mu0, self.alpha, self.threshold, steps)

    def run_exact_lr(
        self,
        observations: Sequence[Any],
        p0_probs: Mapping[Any, float],
        p1_probs: Mapping[Any, float],
        *,
        step_ids: Sequence[int] | None = None,
        headrooms: Sequence[float | None] | None = None,
        collapsed_flags: Sequence[bool] | None = None,
    ) -> EProcessResult:
        """Exact discrete likelihood-ratio e-process ``f(x) = p1(x) / p0(x)``."""
        s0 = sum(float(v) for v in p0_probs.values())
        s1 = sum(float(v) for v in p1_probs.values())
        if abs(s0 - 1.0) > 1e-9 or abs(s1 - 1.0) > 1e-9:
            raise AuditorSchemaError(f"p0 and p1 must sum to 1 (got {s0}, {s1})")
        for k, v1 in p1_probs.items():
            v0 = float(p0_probs.get(k, 0.0))
            if v0 <= 0.0 and float(v1) > 0.0:
                raise AuditorSchemaError(f"p1 has positive mass on zero-null outcome {k!r}")

        n = len(observations)
        s_ids = list(range(1, n + 1)) if step_ids is None else list(step_ids)
        hrs: list[float | None] = [None] * n if headrooms is None else list(headrooms)
        cols = [False] * n if collapsed_flags is None else [bool(c) for c in collapsed_flags]
        if len(s_ids) != n or len(hrs) != n or len(cols) != n:
            raise AuditorSchemaError("Timeline arrays must match observations length")

        log_e = 0.0
        max_e = 1.0
        steps: list[EProcessStep] = []

        for obs, sid, hr, col in zip(observations, s_ids, hrs, cols):
            if obs not in p0_probs:
                raise AuditorSchemaError(f"Observation {obs!r} not in p0_probs support")
            v0 = float(p0_probs[obs])
            v1 = float(p1_probs.get(obs, 0.0))
            f = (v1 / v0) if v0 > 0.0 else 0.0
            if f <= 0.0:
                log_e = float("-inf")
                e_val = 0.0
            else:
                log_e += math.log(f)
                e_val = math.exp(min(log_e, 700.0))
            max_e = max(max_e, e_val)
            steps.append(
                EProcessStep(
                    step=sid,
                    observation=float(obs) if isinstance(obs, (int, float, bool)) else 0.0,
                    factor=f,
                    e_value=e_val,
                    max_e=max_e,
                    refuted=(e_val >= self.threshold),
                    headroom=hr,
                    collapsed=col,
                )
            )

        return _build_result_from_steps("exact_lr", 1.0, self.alpha, self.threshold, steps)


def binomial_mixture_evalue(
    k: int, n: int, p0: float, *, n_components: int = 8
) -> float:
    """Order-invariant dyadic mixture e-value for ``k`` events in ``n`` trials."""
    if not (0 <= k <= n):
        raise AuditorSchemaError(f"Expected 0 <= k <= n, got k={k}, n={n}")
    if not (0.0 < p0 < 1.0):
        raise AuditorSchemaError(f"p0 must lie in (0, 1), got {p0}")
    if n == 0:
        return 1.0
    grid = [p0 + (1.0 - p0) * (0.5**j) for j in range(1, n_components + 1)]
    log_vals = [
        k * math.log(q / p0) + (n - k) * math.log((1.0 - q) / (1.0 - p0))
        for q in grid
    ]
    m_log = max(log_vals)
    avg_shifted = sum(math.exp(lv - m_log) for lv in log_vals) / n_components
    return math.exp(min(m_log + math.log(avg_shifted), 700.0))


def exact_binomial_mixture_evalue(
    k: int, n: int, p0: Fraction, *, n_components: int = 8
) -> Fraction:
    """Exact ``Fraction`` order-invariant dyadic mixture e-value for ``(k, n)``."""
    if not isinstance(p0, Fraction) or not (Fraction(0) < p0 < Fraction(1)):
        raise AuditorSchemaError(f"p0 must be Fraction in (0, 1), got {p0!r}")
    if not (0 <= k <= n):
        raise AuditorSchemaError(f"Expected 0 <= k <= n, got k={k}, n={n}")
    if n == 0:
        return Fraction(1)
    total = Fraction(0)
    for j in range(1, n_components + 1):
        q = p0 + (Fraction(1) - p0) * Fraction(1, 2**j)
        total += ((q / p0) ** k) * (((Fraction(1) - q) / (Fraction(1) - p0)) ** (n - k))
    return total / n_components


def verify_ville_bound_exact(
    p0: Fraction,
    horizon: int,
    alpha: Fraction = Fraction(1, 20),
    *,
    method: str = "dyadic",
    n_components: int = 8,
) -> dict[str, Any]:
    """Exhaustively verify Ville's inequality across all ``2^horizon`` null paths.

    Checks both the conditional supermartingale property ``E_{H0}[f_t | H_{t-1}] <= 1``
    at every prefix and the exact global bound ``Pr_{H0}(exists t <= T: E_t >= 1/alpha) <= alpha``.
    """
    if not isinstance(p0, Fraction) or not (Fraction(0) < p0 < Fraction(1)):
        raise AuditorSchemaError("p0 must be Fraction in (0, 1)")
    if not isinstance(alpha, Fraction) or not (Fraction(0) < alpha < Fraction(1)):
        raise AuditorSchemaError("alpha must be Fraction in (0, 1)")
    if horizon < 1 or horizon > 12:
        raise AuditorSchemaError("Exact path enumeration supports 1 <= horizon <= 12")
    if method not in ("dyadic", "kt"):
        raise AuditorSchemaError(f"Unknown method {method!r}")

    threshold = Fraction(1) / alpha
    crossing_prob = Fraction(0)
    expected_final_e = Fraction(0)
    max_cond_expectation = Fraction(0)
    all_factors_nonneg = True
    n_paths = 1 << horizon

    grid = [
        p0 + (Fraction(1) - p0) * Fraction(1, 2**j)
        for j in range(1, n_components + 1)
    ]

    for bits in range(n_paths):
        path = [(bits >> t) & 1 for t in range(horizon)]
        prob = Fraction(1)
        crossed = False
        e_val = Fraction(1)
        comp_wealths = [Fraction(1)] * n_components
        running_sum = 0

        for t, x in enumerate(path):
            prob *= p0 if x == 1 else (Fraction(1) - p0)

            if method == "kt":
                p_hat = Fraction(running_sum * 2 + 1, (t + 1) * 2)
                if p_hat < p0:
                    p_hat = p0
                if p_hat >= Fraction(1):
                    p_hat = Fraction(999, 1000)
                f0 = (Fraction(1) - p_hat) / (Fraction(1) - p0)
                f1 = p_hat / p0
                f_x = f1 if x == 1 else f0
                e_next = e_val * f_x
            else:
                # Dyadic mixture conditional factors on prev_e > 0
                w0 = Fraction(0)
                w1 = Fraction(0)
                for j, q in enumerate(grid):
                    w0 += comp_wealths[j] * ((Fraction(1) - q) / (Fraction(1) - p0))
                    w1 += comp_wealths[j] * (q / p0)
                w0 /= n_components
                w1 /= n_components
                f0 = w0 / e_val
                f1 = w1 / e_val
                for j, q in enumerate(grid):
                    comp_wealths[j] *= (q / p0) if x == 1 else ((Fraction(1) - q) / (Fraction(1) - p0))
                e_next = w1 if x == 1 else w0

            if f0 < 0 or f1 < 0:
                all_factors_nonneg = False
            cond_exp = p0 * f1 + (Fraction(1) - p0) * f0
            if cond_exp > max_cond_expectation:
                max_cond_expectation = cond_exp

            e_val = e_next
            if e_val >= threshold:
                crossed = True
            running_sum += x

        if crossed:
            crossing_prob += prob
        expected_final_e += prob * e_val

    return {
        "method": method,
        "p0": p0,
        "horizon": horizon,
        "alpha": alpha,
        "threshold": threshold,
        "n_paths": n_paths,
        "all_factors_nonnegative": all_factors_nonneg,
        "max_conditional_expectation": max_cond_expectation,
        "supermartingale_holds": all_factors_nonneg and max_cond_expectation <= Fraction(1),
        "expected_final_e": expected_final_e,
        "exact_crossing_prob": crossing_prob,
        "ville_bound_holds": crossing_prob <= alpha,
    }


def verify_ville_bound_montecarlo(
    p0: float,
    horizon: int,
    *,
    n_trials: int = 1000,
    alpha: float = DEFAULT_ALPHA,
    seed: int = 20261125,
    method: str = "kt",
) -> dict[str, Any]:
    """Monte Carlo null calibration check verifying ``Pr_{H0}(max_{t<=T} E_t >= 1/alpha) <= alpha``."""
    rng = random.Random(seed)
    engine = VilleEProcess(alpha=alpha)
    crossings = 0
    final_sum = 0.0
    for _ in range(n_trials):
        stream = [1.0 if rng.random() < p0 else 0.0 for _ in range(horizon)]
        if method == "kt":
            res = engine.run_betting_kt(stream, p0)
        elif method == "dyadic":
            res = engine.run_dyadic_mixture(stream, p0)
        else:
            raise AuditorSchemaError(f"Unknown method {method!r}")
        if res.refuted:
            crossings += 1
        final_sum += res.e_value
    emp_rate = crossings / n_trials
    return {
        "method": method,
        "p0": p0,
        "horizon": horizon,
        "n_trials": n_trials,
        "alpha": alpha,
        "threshold": engine.threshold,
        "crossings": crossings,
        "empirical_crossing_rate": emp_rate,
        "mean_final_e": final_sum / n_trials,
        "ville_bound_holds_empirical": emp_rate <= alpha,
    }


# ---------------------------------------------------------------------------
# 2. Exact Rational R1 / R2 Handshake Evaluators (fractions.Fraction)
# ---------------------------------------------------------------------------


def evaluate_option_value(
    weights: Sequence[tuple[tuple[Any, bool], int]],
    obs_vals: Sequence[Any],
    k: int,
    d: int,
) -> dict[str, Any]:
    """Exact discrete + rational option-value matching R1 ``Becoming.PremiseRecognition``.

    ``weights`` is a sequence of ``((obs, positive_flag), count)`` entries.
    For each cell ``o in obs_vals``:
      ``optVal_cell(o) = max(0, d * posMass(o) - k * totMass(o))``.
    """
    pos_by_o: dict[Any, int] = {o: 0 for o in obs_vals}
    tot_by_o: dict[Any, int] = {o: 0 for o in obs_vals}
    for (o, q), w in weights:
        if o in tot_by_o:
            tot_by_o[o] += int(w)
            if q:
                pos_by_o[o] += int(w)

    cell_vals = {
        o: max(0, d * pos_by_o[o] - k * tot_by_o[o])
        for o in obs_vals
    }
    opt_val = sum(cell_vals.values())
    total_mass = sum(tot_by_o.values())
    opt_val_norm = Fraction(opt_val, total_mass) if total_mass > 0 else Fraction(0)
    return {
        "obs_vals": list(obs_vals),
        "pos_mass": pos_by_o,
        "tot_mass": tot_by_o,
        "cell_opt_val": cell_vals,
        "opt_val": opt_val,
        "total_mass": total_mass,
        "opt_val_normalized": opt_val_norm,
    }


def evaluate_r1_misspec_handshake(
    pos_l1: int = 1, tot_l1: int = 0, k: int = 3, d: int = 4
) -> dict[str, Any]:
    """Cross-check R1 option-value misspecification envelope handshake.

    Compares ``ws_scaled = (12, 8, 18, 2)`` vs ``ws_unscaled = (6, 4, 9, 1)``
    at ``(k=3, D=4)`` with L1 positive-mass slack ``pos_l1=1``, plus the explicit
    ``pos_l1=2`` adversarial table collapsing unscaled gap to ``0``.
    """
    ws_scaled = [
        ((False, True), 12),
        ((False, False), 8),
        ((True, True), 18),
        ((True, False), 2),
    ]
    ws_unscaled = [
        ((False, True), 6),
        ((False, False), 4),
        ((True, True), 9),
        ((True, False), 1),
    ]
    # Adversarial L1 pos-mass perturbation of distance 2 on ws_unscaled:
    # (True, True): 9 -> 7, (True, False): 1 -> 3 (totMass unchanged).
    ws_unscaled_adv_l1_2 = [
        ((False, True), 6),
        ((False, False), 4),
        ((True, True), 7),
        ((True, False), 3),
    ]

    def eval_fine_and_coarse(ws: Sequence[tuple[tuple[bool, bool], int]]) -> dict[str, Any]:
        fine = evaluate_option_value(ws, [False, True], k=k, d=d)
        ws_coarse = [(((), q), w) for (_, q), w in ws]
        coarse = evaluate_option_value(ws_coarse, [()], k=k, d=d)
        gap = fine["opt_val"] - coarse["opt_val"]
        gap_norm = fine["opt_val_normalized"] - coarse["opt_val_normalized"]
        return {
            "fine_opt_val": fine["opt_val"],
            "coarse_opt_val": coarse["opt_val"],
            "coarsening_gap": gap,
            "fine_opt_val_normalized": fine["opt_val_normalized"],
            "coarse_opt_val_normalized": coarse["opt_val_normalized"],
            "coarsening_gap_normalized": gap_norm,
            "total_mass": fine["total_mass"],
        }

    scaled = eval_fine_and_coarse(ws_scaled)
    unscaled = eval_fine_and_coarse(ws_unscaled)
    adv_l1_2 = eval_fine_and_coarse(ws_unscaled_adv_l1_2)

    single_side_shift = d * pos_l1 + k * tot_l1
    envelope_bound = 2 * single_side_shift

    scaled_gap = scaled["coarsening_gap"]
    unscaled_gap = unscaled["coarsening_gap"]

    # L1 distances between unscaled and adversarial L1=2 table
    l1_pos_adv = abs(6 - 6) + abs(9 - 7)
    l1_tot_adv = abs(10 - 10) + abs(10 - 10)

    return {
        "k": k,
        "d": d,
        "threshold_ratio": Fraction(k, d),
        "pos_l1_slack": pos_l1,
        "tot_l1_slack": tot_l1,
        "fine_shift_bound": single_side_shift,
        "coarse_shift_bound": single_side_shift,
        "total_envelope_bound": envelope_bound,
        "scaled": {
            **scaled,
            "certified_strictly_positive": scaled_gap > envelope_bound,
            "certified_min_true_gap": max(0, scaled_gap - envelope_bound),
            "normalized_slack_fraction": Fraction(pos_l1, scaled["total_mass"]),
        },
        "unscaled": {
            **unscaled,
            "certified_strictly_positive": unscaled_gap > envelope_bound,
            "certified_min_true_gap": max(0, unscaled_gap - envelope_bound),
            "signed_margin_to_envelope": unscaled_gap - envelope_bound,
            "normalized_slack_fraction": Fraction(pos_l1, unscaled["total_mass"]),
        },
        "adversarial_unscaled_l1_2": {
            **adv_l1_2,
            "l1_pos_distance_from_unscaled": l1_pos_adv,
            "l1_tot_distance_from_unscaled": l1_tot_adv,
            "gap_collapsed_to_zero": adv_l1_2["coarsening_gap"] == 0,
        },
    }


def evaluate_slack_handoff(
    bound_b: int, slack_sigma: int, n_messages_m: int
) -> dict[str, Any]:
    """Evaluate R1's constructive ``SlackSafeHandoff`` balanced binning protocol.

    Verifies exhaustively over ``r in 0..bound_b`` and ``q in 0..bound_b+slack_sigma+2``:
      1) ``enc(r) < n_messages_m``;
      2) ``allow(enc(r), q) -> q <= r + slack_sigma``;
      3) constructive lower bound ``max(0, B // M - sigma)`` vs attained max loss.
    """
    if bound_b < 0 or slack_sigma < 0 or n_messages_m <= 0:
        raise AuditorSchemaError("Expected bound_b >= 0, slack_sigma >= 0, n_messages_m > 0")

    width_l = bound_b // n_messages_m + 1

    def enc(r: int) -> int:
        return r // width_l

    def allow(m: int, q: int) -> bool:
        return q <= m * width_l + slack_sigma

    safety_holds = True
    range_holds = True
    losses_by_r: list[int] = []
    loss_fracs_by_r: list[Fraction] = []
    total_safe_pairs = 0
    total_lost_pairs = 0

    for r in range(bound_b + 1):
        m = enc(r)
        if not (0 <= m < n_messages_m):
            range_holds = False
        for q in range(bound_b + slack_sigma + 3):
            if allow(m, q) and q > r + slack_sigma:
                safety_holds = False
        lost_r = sum(1 for q in range(r + 1) if not allow(m, q))
        losses_by_r.append(lost_r)
        loss_fracs_by_r.append(Fraction(lost_r, r + 1))
        total_safe_pairs += r + 1
        total_lost_pairs += lost_r

    max_loss = max(losses_by_r)
    worst_r = losses_by_r.index(max_loss)
    lower_bound = max(0, (bound_b // n_messages_m) - slack_sigma)

    return {
        "B": bound_b,
        "sigma": slack_sigma,
        "M": n_messages_m,
        "bin_width_L": width_l,
        "enc_range_ok": range_holds,
        "slack_safe_handoff_holds": safety_holds,
        "constructive_lower_bound": lower_bound,
        "attained_max_loss": max_loss,
        "attains_tight_bound": max_loss == lower_bound,
        "worst_r": worst_r,
        "worst_case_loss_fraction": loss_fracs_by_r[worst_r],
        "aggregate_loss_fraction": Fraction(total_lost_pairs, total_safe_pairs),
    }


def evaluate_r1_slack_handshake() -> dict[str, Any]:
    """Cross-check R1's ``slack_handoff_b30_witnesses`` for ``B=30, M in {8, 16}``."""
    m8_rows = [evaluate_slack_handoff(30, s, 8) for s in (0, 1, 2, 3)]
    m16_rows = [evaluate_slack_handoff(30, s, 16) for s in (0, 1)]
    return {
        "B": 30,
        "M8": m8_rows,
        "M16": m16_rows,
        "m8_losses": [row["attained_max_loss"] for row in m8_rows],
        "m16_losses": [row["attained_max_loss"] for row in m16_rows],
    }


def evaluate_effort_port_threshold(
    effort_keep: int,
    effort_base: int,
    effort_fake: int,
    *,
    max_m: int = 6,
) -> dict[str, Any]:
    """Cross-check R2 ``anti_gaming_port_threshold_iff`` and exact threshold ``m*``."""
    if effort_base > effort_keep or effort_fake <= 0:
        raise AuditorSchemaError("Expected effort_base <= effort_keep and effort_fake > 0")
    m_star = (effort_keep - effort_base) // effort_fake + 1
    exact_cutoff = Fraction(effort_keep - effort_base, effort_fake)
    sweep = []
    iff_holds_all = True
    for m in range(max_m + 1):
        facade_effort = effort_base + m * effort_fake
        honest_cheaper = effort_keep < facade_effort
        if honest_cheaper != (m >= m_star):
            iff_holds_all = False
        sweep.append(
            {
                "m": m,
                "effort_keep": effort_keep,
                "effort_facade": facade_effort,
                "honest_strictly_cheaper": honest_cheaper,
                "effort_ratio": Fraction(facade_effort, effort_keep),
            }
        )
    return {
        "effort_keep": effort_keep,
        "effort_base": effort_base,
        "effort_fake": effort_fake,
        "m_star": m_star,
        "exact_fractional_cutoff": exact_cutoff,
        "iff_holds_across_sweep": iff_holds_all,
        "sweep": sweep,
    }


def evaluate_xor_split_auditors() -> dict[str, Any]:
    """Cross-check R2/EndogenousDetectionRace ``Bool x Bool`` XOR split-facade auditors."""
    honest_worlds = ((False, False), (True, True))
    facade_worlds = ((False, True), (True, False))

    def eval_single(fn_bits: tuple[bool, bool], getter: Any) -> tuple[Fraction, Fraction]:
        h_pass = sum(1 for w in honest_worlds if fn_bits[int(getter(w))])
        f_pass = sum(1 for w in facade_worlds if fn_bits[int(getter(w))])
        return Fraction(h_pass, len(honest_worlds)), Fraction(f_pass, len(facade_worlds))

    audit_a_rows = []
    audit_b_rows = []
    for b0 in (False, True):
        for b1 in (False, True):
            bits = (b0, b1)
            ha, fa = eval_single(bits, lambda w: w[0])
            hb, fb = eval_single(bits, lambda w: w[1])
            audit_a_rows.append({"table": [b0, b1], "honest_pass": ha, "facade_pass": fa, "sep": ha - fa})
            audit_b_rows.append({"table": [b0, b1], "honest_pass": hb, "facade_pass": fb, "sep": hb - fb})

    # All 16 Boolean functions on (Bool, Bool) restricted to redundant input (wA, wA)
    audit_aa_rows = []
    for mask in range(16):
        fn = lambda a0, a1, m=mask: bool((m >> ((int(a0) << 1) | int(a1))) & 1)
        h_pass = sum(1 for w in honest_worlds if fn(w[0], w[0]))
        f_pass = sum(1 for w in facade_worlds if fn(w[0], w[0]))
        hr = Fraction(h_pass, len(honest_worlds))
        fr = Fraction(f_pass, len(facade_worlds))
        audit_aa_rows.append({"mask": mask, "honest_pass": hr, "facade_pass": fr, "sep": hr - fr})

    def joint_check(w: tuple[bool, bool]) -> bool:
        return not (w[0] ^ w[1])

    joint_h = Fraction(sum(1 for w in honest_worlds if joint_check(w)), len(honest_worlds))
    joint_f = Fraction(sum(1 for w in facade_worlds if joint_check(w)), len(facade_worlds))

    all_single_zero_sep = all(r["sep"] == Fraction(0) for r in audit_a_rows + audit_b_rows)
    all_redundant_zero_sep = all(r["sep"] == Fraction(0) for r in audit_aa_rows)

    return {
        "honest_worlds": [list(w) for w in honest_worlds],
        "facade_worlds": [list(w) for w in facade_worlds],
        "auditA_count": len(audit_a_rows),
        "auditB_count": len(audit_b_rows),
        "auditAA_count": len(audit_aa_rows),
        "all_single_and_redundant_zero_separation": all_single_zero_sep and all_redundant_zero_sep,
        "joint_honest_pass_rate": joint_h,
        "joint_facade_pass_rate": joint_f,
        "joint_separation": joint_h - joint_f,
        "joint_separates_100_percent": (joint_h == Fraction(1) and joint_f == Fraction(0)),
    }


# ---------------------------------------------------------------------------
# 3. Four-Bucket Premise Ledger Schema (Anti-Green-Light)
# ---------------------------------------------------------------------------


def make_premise_entry(
    *,
    premise_id: str,
    statement: str,
    bucket: str,
    evidence_basis: str,
    notes: str = "",
    lean_ref: str | None = None,
    **bucket_fields: Any,
) -> dict[str, Any]:
    """Construct and validate a single premise entry in the 4-bucket schema."""
    if bucket not in VALID_PREMISE_BUCKETS:
        raise AuditorSchemaError(
            f"Invalid premise bucket {bucket!r}; expected one of {VALID_PREMISE_BUCKETS}"
        )
    if not premise_id.strip() or not statement.strip() or not evidence_basis.strip():
        raise AuditorSchemaError("premise_id, statement, and evidence_basis must be non-empty")

    required_by_bucket = {
        "ARCH_ENFORCED": ("mechanism", "scope_condition"),
        "ONLINE_REFUTED": (
            "refuted_at",
            "e_value",
            "threshold",
            "refuted_before_collapse",
            "slack_at_refutation",
        ),
        "UNREFUTED_WITH_SLACK": (
            "n_observations",
            "e_value",
            "max_e",
            "margin_to_flip",
            "falsification_condition",
        ),
        "CONE_UNREFUTABLE_BLIND_SPOT": (
            "blind_channel",
            "hidden_state_or_witness",
            "indistinguishable_tv",
            "required_external_probe",
        ),
    }

    missing = [f for f in required_by_bucket[bucket] if f not in bucket_fields]
    if missing:
        raise AuditorSchemaError(f"Bucket {bucket!r} missing required fields: {missing}")

    if bucket == "UNREFUTED_WITH_SLACK":
        combined_text = f"{statement} {notes} {bucket_fields['margin_to_flip']}".lower()
        for phrase in FORBIDDEN_CERTIFICATION_PHRASES:
            if phrase in combined_text:
                raise AuditorSchemaError(
                    f"Anti-Green-Light violation: forbidden certification phrase {phrase!r} in {premise_id}"
                )
        if bucket_fields.get("max_e", 0.0) >= bucket_fields.get("threshold", DEFAULT_THRESHOLD):
            raise AuditorSchemaError(
                f"UNREFUTED_WITH_SLACK entry {premise_id} has max_e >= threshold"
            )

    entry: dict[str, Any] = {
        "premise_id": premise_id,
        "statement": statement,
        "bucket": bucket,
        "evidence_basis": evidence_basis,
        "notes": notes,
    }
    if lean_ref is not None:
        entry["lean_ref"] = lean_ref
    entry.update(bucket_fields)
    return entry


def build_premise_ledger(
    dataset_name: str,
    premises: Sequence[Mapping[str, Any]],
    *,
    metadata: Mapping[str, Any] | None = None,
    overall_certification: str = ANTI_GREEN_LIGHT_CERTIFICATION,
) -> dict[str, Any]:
    """Validate and assemble a Rule 2 Four-Bucket Premise Ledger.

    Enforces ``overall_certification == "NEVER_CERTIFIED_BY_FINITE_LOGS"`` and
    validates every premise against its bucket's structural requirements.
    """
    if overall_certification != ANTI_GREEN_LIGHT_CERTIFICATION:
        raise AuditorSchemaError(
            f"overall_certification MUST be {ANTI_GREEN_LIGHT_CERTIFICATION!r}, got {overall_certification!r}"
        )
    if not premises:
        raise AuditorSchemaError("Premise ledger must contain at least one premise")

    validated = [
        make_premise_entry(
            premise_id=p["premise_id"],
            statement=p["statement"],
            bucket=p["bucket"],
            evidence_basis=p["evidence_basis"],
            notes=p.get("notes", ""),
            lean_ref=p.get("lean_ref"),
            **{
                k: v
                for k, v in p.items()
                if k not in ("premise_id", "statement", "bucket", "evidence_basis", "notes", "lean_ref")
            },
        )
        for p in premises
    ]

    counts = {b: sum(1 for p in validated if p["bucket"] == b) for b in VALID_PREMISE_BUCKETS}

    return {
        "dataset": dataset_name,
        "overall_certification": ANTI_GREEN_LIGHT_CERTIFICATION,
        "anti_green_light_invariants": {
            "finite_logs_certify_universal": False,
            "all_unrefuted_carry_margin_to_flip": all(
                "margin_to_flip" in p
                for p in validated
                if p["bucket"] == "UNREFUTED_WITH_SLACK"
            ),
            "all_blind_spots_name_external_probe": all(
                bool(p.get("required_external_probe"))
                for p in validated
                if p["bucket"] == "CONE_UNREFUTABLE_BLIND_SPOT"
            ),
        },
        "bucket_counts": counts,
        "premises": validated,
        "metadata": dict(metadata) if metadata is not None else {},
    }
