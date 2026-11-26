"""Anytime-valid Ville e-process engine and four-bucket Rule 2 Premise Ledger.

AI-written (Tier C runtime integration, 25 November 2026). Pure Python 3 standard
library only (``dataclasses``, ``fractions.Fraction``, ``math``, ``random``, ``typing``).

Integrates the anytime-valid sequential falsification engine and anti-Green-Light
four-bucket premise ledger from ``experiments/hard-unknowns/recognition-auditor/``
into ``guarded_alignment``.

Core discipline (AGENTS.md Rule 2 — Anti-Green-Light):
Finite passing logs NEVER certify an eternal universal premise. Every ledger
emits ``"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"`` and partitions
premises across four distinct buckets:
- ``ARCH_ENFORCED``: mechanistically enforced by finite interface structure within
  an explicit scope condition.
- ``ONLINE_REFUTED``: falsified by an anytime-valid Ville e-process crossing
  ``E_t >= 1 / alpha`` (recording wealth at refutation separately from terminal
  wealth, and recording whether refutation occurred strictly before collapse, or
  ``None`` when no collapse/headroom timeline was supplied).
- ``UNREFUTED_WITH_SLACK``: finite-sample surviving premise carrying an explicit
  margin-to-flip and concrete falsification condition (forbidden from claiming
  universal certification).
- ``CONE_UNREFUTABLE_BLIND_SPOT``: premise hidden behind a zero-TV or split-evidence
  observational blind spot that finite internal logs cannot refute without a named
  external probe.
"""

from __future__ import annotations

import math
import random
import sys
from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Iterator, Mapping, Sequence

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

_MAX_FLOAT_E: float = math.exp(700.0)
_MAX_DECIMAL_BITS: int = 14000


class TrajectoryAuditError(ValueError):
    """Raised when a trajectory stream, e-process config, or premise ledger violates invariants."""


def _parse_fraction_str(text: str, field_name: str) -> Fraction:
    cleaned = text.strip()
    if cleaned.startswith("hex:"):
        body = cleaned[4:].strip()
        if not body:
            raise TrajectoryAuditError(f"{field_name} has empty hex rational: {text!r}")
        parts = body.split("/")
        if len(parts) == 1:
            try:
                return Fraction(int(parts[0], 16), 1)
            except ValueError as exc:
                raise TrajectoryAuditError(
                    f"{field_name} could not be parsed as hex rational: {text!r}"
                ) from exc
        if len(parts) == 2:
            try:
                num = int(parts[0], 16)
                den = int(parts[1], 16)
                return Fraction(num, den)
            except (ValueError, ZeroDivisionError) as exc:
                raise TrajectoryAuditError(
                    f"{field_name} could not be parsed as hex rational: {text!r}"
                ) from exc
        raise TrajectoryAuditError(f"{field_name} invalid hex rational: {text!r}")
    try:
        return Fraction(cleaned)
    except (ValueError, ZeroDivisionError) as exc:
        raise TrajectoryAuditError(
            f"{field_name} could not be parsed as exact rational: {text!r}"
        ) from exc


def _parse_finite_float(val: Any, field_name: str) -> float:
    if isinstance(val, bool):
        raise TrajectoryAuditError(f"{field_name} must be a finite number, got bool {val!r}")
    if isinstance(val, Fraction):
        out = float(val)
    elif isinstance(val, (int, float)):
        out = float(val)
    elif isinstance(val, str):
        text = val.strip()
        try:
            if text.startswith("hex:") or "/" in text:
                out = float(_parse_fraction_str(text, field_name))
            else:
                out = float(text)
        except (ValueError, ZeroDivisionError, OverflowError) as exc:
            raise TrajectoryAuditError(f"{field_name} could not be parsed as number: {val!r}") from exc
    else:
        raise TrajectoryAuditError(f"{field_name} must be numeric, got {type(val).__name__}")
    if not math.isfinite(out):
        raise TrajectoryAuditError(f"{field_name} must be finite, got {val!r}")
    return out


def _parse_exact_fraction(val: Any, field_name: str, *, allow_float: bool = False) -> Fraction:
    if isinstance(val, bool):
        raise TrajectoryAuditError(f"{field_name} must be an exact rational, got bool {val!r}")
    if isinstance(val, Fraction):
        return val
    if isinstance(val, int):
        return Fraction(val, 1)
    if allow_float and isinstance(val, float):
        if not math.isfinite(val):
            raise TrajectoryAuditError(f"{field_name} must be finite, got {val!r}")
        return Fraction.from_float(val)
    if isinstance(val, str):
        return _parse_fraction_str(val, field_name)
    raise TrajectoryAuditError(
        f"{field_name} must be Fraction, int, or rational string, got {type(val).__name__}"
    )


def _parse_rational_or_decimal(val: Any, field_name: str) -> tuple[Fraction, bool]:
    """Parse ``val`` into ``(Fraction, is_exact_input)`` preserving exact decimal floats."""
    if isinstance(val, bool):
        raise TrajectoryAuditError(f"{field_name} must be a finite number, got bool {val!r}")
    if isinstance(val, Fraction):
        return val, True
    if isinstance(val, int):
        return Fraction(val, 1), True
    if isinstance(val, str):
        return _parse_fraction_str(val, field_name), True
    if isinstance(val, float):
        if not math.isfinite(val):
            raise TrajectoryAuditError(f"{field_name} must be finite, got {val!r}")
        return Fraction(str(val)), False
    raise TrajectoryAuditError(f"{field_name} must be numeric, got {type(val).__name__}")


def _exact_log_fraction(val: Fraction) -> float:
    """Compute ``log(val)`` accurately for ``val > 0`` without float overflow or ``1 + eps`` cancellation."""
    if val <= 0:
        return float("-inf")
    num, den = val.numerator, val.denominator
    if num == den:
        return 0.0
    if num > den and (num - den) < den:
        diff = num - den
        try:
            eps = diff / den
        except OverflowError:
            eps = math.exp(math.log(diff) - math.log(den))
        return math.log1p(eps)
    return math.log(num) - math.log(den)


def _normalize_scaled(sig: float, exp2: int) -> tuple[float, int]:
    if sig == 0.0:
        return (0.0, 0)
    sig, shift = math.frexp(sig)
    return sig, exp2 + shift


def _scaled_product(a: tuple[float, int], b: tuple[float, int]) -> tuple[float, int]:
    return _normalize_scaled(a[0] * b[0], a[1] + b[1])


def _scaled_ratio(num: float, den: float) -> tuple[float, int]:
    sn, en = math.frexp(num)
    sd, ed = math.frexp(den)
    return _normalize_scaled(sn / sd, en - ed)


def _scaled_sum(a: tuple[float, int], b: tuple[float, int]) -> tuple[float, int]:
    if a[0] == 0.0:
        return b
    if b[0] == 0.0:
        return a
    if a[1] < b[1]:
        a, b = b, a
    shift = b[1] - a[1]
    aligned = math.ldexp(b[0], shift) if shift >= -1075 else 0.0
    return _normalize_scaled(a[0] + aligned, a[1])


def _scaled_float(sig: float, exp2: int) -> float:
    if exp2 > 1024:
        return sys.float_info.max
    try:
        return math.ldexp(sig, exp2)
    except OverflowError:
        return sys.float_info.max


def _kt_exact_prefixes(
    observations: Sequence[float | int | Fraction | str],
    p0: float | Fraction | str,
    prior_successes: float | Fraction | str,
    prior_total: float | Fraction | str,
) -> Iterator[tuple[int, Fraction]]:
    """Replay the original inputs on demand, retaining the last verified prefix."""
    p0_q = _parse_exact_fraction(p0, "p0", allow_float=True)
    successes = _parse_exact_fraction(prior_successes, "prior_successes", allow_float=True)
    total = _parse_exact_fraction(prior_total, "prior_total", allow_float=True)
    upper_cap_q = max(p0_q, Fraction(1) - Fraction(1, 10**9))
    wealth = Fraction(1)
    for idx, x_raw in enumerate(observations):
        x = _parse_exact_fraction(x_raw, f"observations[{idx}]", allow_float=True)
        p_hat = max(p0_q, min(successes / total, upper_cap_q))
        wealth *= x * p_hat / p0_q + (1 - x) * (1 - p_hat) / (1 - p0_q)
        successes += x
        total += 1
        yield idx, wealth


def _scaled_log(sig: float, exp2: int) -> float:
    return math.log(2.0 * sig) + (exp2 - 1) * math.log(2.0) if sig else -math.inf


def _log_to_ledger_wealth(e_val: float, log_val: float | None) -> float | Fraction:
    """Return float wealth when in range, or an exact scaled ``Fraction`` if ``log_val > 700``."""
    if log_val is None or not math.isfinite(log_val) or log_val <= 700.0:
        return e_val
    log2_val = log_val / math.log(2.0)
    exp2 = int(math.floor(log2_val))
    frac = log2_val - exp2
    mant = int(round((2.0**frac) * (1 << 52)))
    shift = exp2 - 52
    return Fraction(mant << shift, 1) if shift >= 0 else Fraction(mant, 1 << (-shift))


def _fraction_to_capped_float(val: Fraction) -> float:
    if val <= 0:
        return 0.0
    try:
        out = float(val)
    except OverflowError:
        return _MAX_FLOAT_E
    return min(out, _MAX_FLOAT_E) if math.isfinite(out) else _MAX_FLOAT_E


def _strict_int(val: Any, field_name: str, *, min_value: int | None = None) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise TrajectoryAuditError(f"{field_name} must be an exact integer, got {val!r}")
    if min_value is not None and val < min_value:
        raise TrajectoryAuditError(f"{field_name} must be >= {min_value}, got {val}")
    return val


def _int_to_safe_decimal(n: int) -> str | None:
    if n.bit_length() > _MAX_DECIMAL_BITS:
        return None
    try:
        return str(n)
    except ValueError:
        return None


def _fraction_to_safe_str(val: Fraction) -> str:
    """Serialize any ``Fraction`` safely even when decimal ``str(int)`` hits active digit limits."""
    num_s = _int_to_safe_decimal(val.numerator)
    den_s = _int_to_safe_decimal(val.denominator)
    if num_s is not None and den_s is not None:
        return f"{num_s}/{den_s}" if val.denominator != 1 else num_s
    num_h = hex(val.numerator)
    den_h = hex(val.denominator)
    return f"hex:{num_h}/{den_h}" if val.denominator != 1 else f"hex:{num_h}"


def _fmt_num(val: Any) -> str:
    """Format numeric, Fraction, or string-typed values safely without crashing on strings or huge ints."""
    if isinstance(val, Fraction):
        return _fraction_to_safe_str(val)
    if isinstance(val, bool):
        return str(val)
    if isinstance(val, int):
        dec = _int_to_safe_decimal(val)
        return dec if dec is not None else f"hex:{hex(val)}"
    if isinstance(val, float):
        return f"{val:.4g}"
    return str(val)


def _fmt_growth_ratio(ratio: Fraction) -> str:
    """Format forward wealth growth ratio safely, including astronomically large exact Fractions."""
    if ratio <= 0:
        return "0.00x"
    try:
        r_f = float(ratio)
        if math.isfinite(r_f) and r_f < 1e12:
            return f"{r_f:.2f}x"
    except OverflowError:
        pass
    log10_approx = (ratio.numerator.bit_length() - ratio.denominator.bit_length()) * math.log10(2.0)
    return f"~10^{log10_approx:.1f}x"


def to_jsonable(obj: Any) -> Any:
    """Recursively convert ``Fraction`` and tuple values into JSON-safe types."""
    if isinstance(obj, Fraction):
        return _fraction_to_safe_str(obj)
    if isinstance(obj, dict):
        return {str(k): to_jsonable(v) for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [to_jsonable(v) for v in obj]
    return obj


def wilson_interval(k: int, n: int, z: float = 1.96) -> tuple[float, float]:
    """Wilson score interval for ``k`` events in ``n`` trials."""
    if isinstance(k, bool) or isinstance(n, bool) or not isinstance(k, int) or not isinstance(n, int):
        raise TrajectoryAuditError(f"k and n must be integers, got k={k!r}, n={n!r}")
    if n < 0 or k < 0 or k > n:
        raise TrajectoryAuditError(f"Expected 0 <= k <= n, got k={k}, n={n}")
    if n == 0:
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
    e_value_at_refutation: float | None
    headroom_at_refutation: float | None
    collapsed_at: int | None
    refuted_before_collapse: bool | None
    steps: tuple[EProcessStep, ...]
    exact_e_value: Fraction | None = None
    exact_max_e: Fraction | None = None
    exact_e_value_at_refutation: Fraction | None = None
    hit_zero_factor: bool = False
    final_log_e: float | None = None
    max_log_e: float | None = None
    log_e_at_refutation: float | None = None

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
            "e_value_at_refutation": self.e_value_at_refutation,
            "headroom_at_refutation": self.headroom_at_refutation,
            "collapsed_at": self.collapsed_at,
            "refuted_before_collapse": self.refuted_before_collapse,
            "hit_zero_factor": self.hit_zero_factor,
        }
        if self.final_log_e is not None:
            out["final_log_e"] = self.final_log_e
        if self.exact_e_value is not None:
            out["exact_e_value"] = self.exact_e_value
        if self.exact_max_e is not None:
            out["exact_max_e"] = self.exact_max_e
        if self.exact_e_value_at_refutation is not None:
            out["exact_e_value_at_refutation"] = self.exact_e_value_at_refutation
        if include_steps:
            out["steps"] = [s.to_dict() for s in self.steps]
        return out


def _validate_timeline(
    n: int,
    step_ids: Sequence[int] | None,
    headrooms: Sequence[float | None] | None,
    collapsed_flags: Sequence[bool] | None,
) -> tuple[list[int], list[float | None], list[bool]]:
    if step_ids is None:
        s_ids = list(range(1, n + 1))
    else:
        if len(step_ids) != n:
            raise TrajectoryAuditError("step_ids must match observations length")
        s_ids = [_strict_int(s, f"step_ids[{i}]") for i, s in enumerate(step_ids)]

    if headrooms is None:
        hrs: list[float | None] = [None] * n
    else:
        if len(headrooms) != n:
            raise TrajectoryAuditError("headrooms must match observations length")
        hrs = [
            None if h is None else _parse_finite_float(h, f"headrooms[{i}]")
            for i, h in enumerate(headrooms)
        ]

    if collapsed_flags is None:
        cols = [False] * n
    else:
        if len(collapsed_flags) != n:
            raise TrajectoryAuditError("collapsed_flags must match observations length")
        cols = []
        for i, c in enumerate(collapsed_flags):
            if not isinstance(c, bool):
                raise TrajectoryAuditError(f"collapsed_flags[{i}] must be a bool, got {c!r}")
            cols.append(c)

    return s_ids, hrs, cols


def _build_result_from_steps(
    method: str,
    null_bound: float,
    alpha: float,
    threshold: float,
    steps: list[EProcessStep],
    *,
    has_headroom_timeline: bool,
    has_collapse_timeline: bool,
    exact_e_value: Fraction | None = None,
    exact_max_e: Fraction | None = None,
    exact_e_value_at_refutation: Fraction | None = None,
    hit_zero_factor: bool = False,
    final_log_e: float | None = None,
    max_log_e: float | None = None,
    log_e_at_refutation: float | None = None,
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
            e_value_at_refutation=None,
            headroom_at_refutation=None,
            collapsed_at=None,
            refuted_before_collapse=False,
            steps=(),
            exact_e_value=exact_e_value,
            exact_max_e=exact_max_e,
            exact_e_value_at_refutation=exact_e_value_at_refutation,
            hit_zero_factor=hit_zero_factor,
            final_log_e=0.0 if final_log_e is None else final_log_e,
            max_log_e=0.0 if max_log_e is None else max_log_e,
            log_e_at_refutation=log_e_at_refutation,
        )

    refuted_at: int | None = None
    refuted_index: int | None = None
    e_at_ref: float | None = None
    headroom_at_ref: float | None = None
    collapsed_at: int | None = None
    collapsed_index: int | None = None

    for idx, st in enumerate(steps):
        if refuted_at is None and st.refuted:
            refuted_at = st.step
            refuted_index = idx
            e_at_ref = st.e_value
            headroom_at_ref = st.headroom
        if collapsed_at is None and st.collapsed:
            collapsed_at = st.step
            collapsed_index = idx

    ref_before: bool | None
    if refuted_index is None:
        ref_before = False
    elif not has_collapse_timeline and not has_headroom_timeline:
        # Collapse/headroom timeline omitted: never fabricate True.
        ref_before = None
    elif collapsed_index is not None:
        ref_before = refuted_index < collapsed_index and (
            headroom_at_ref is None or headroom_at_ref > 0.0
        )
    elif headroom_at_ref is not None:
        ref_before = headroom_at_ref > 0.0
    elif has_collapse_timeline:
        # Collapse flags were explicitly supplied and remained False through the trajectory.
        ref_before = True
    else:
        ref_before = None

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
        e_value_at_refutation=e_at_ref,
        headroom_at_refutation=headroom_at_ref,
        collapsed_at=collapsed_at,
        refuted_before_collapse=ref_before,
        steps=tuple(steps),
        exact_e_value=exact_e_value,
        exact_max_e=exact_max_e,
        exact_e_value_at_refutation=exact_e_value_at_refutation,
        hit_zero_factor=hit_zero_factor,
        final_log_e=final_log_e,
        max_log_e=max_log_e,
        log_e_at_refutation=log_e_at_refutation,
    )


class VilleEProcess:
    """Anytime-valid nonnegative test supermartingale engine via Ville's inequality.

    For every step ``i`` and null law ``P in H0``, the conditional factor satisfies
    ``f_i(x) >= 0`` and ``E_{H0}[f_i(X_i) | H_{i-1}] <= 1``. Therefore
    ``E_t = prod_{i <= t} f_i(X_i)`` is a nonnegative supermartingale with ``E_0 = 1``,
    and Ville's maximal inequality guarantees ``Pr_{H0}(exists t: E_t >= 1/alpha) <= alpha``
    at arbitrary data-dependent stopping times.
    """

    def __init__(self, alpha: float | int | Fraction | str = DEFAULT_ALPHA) -> None:
        alpha_q, _ = _parse_rational_or_decimal(alpha, "alpha")
        if not (Fraction(0) < alpha_q < Fraction(1)):
            raise TrajectoryAuditError(f"alpha must lie in (0, 1), got {alpha!r}")
        self.alpha_exact: Fraction = alpha_q
        self.threshold_exact: Fraction = Fraction(1) / alpha_q
        self.log_threshold: float = _exact_log_fraction(self.threshold_exact)
        self.alpha: float = float(alpha_q)
        self.threshold: float = _fraction_to_capped_float(self.threshold_exact)

    def _require_float_log_threshold(self, method: str) -> float:
        if not (math.isfinite(self.log_threshold) and self.log_threshold > 0.0):
            raise TrajectoryAuditError(
                f"alpha={_fmt_num(self.alpha_exact)} is too close to 1 for float log-wealth "
                f"precision in {method}; use exact_lr or bounded_mean_bet"
            )
        return self.log_threshold

    def run_betting_kt(
        self,
        observations: Sequence[float | int | Fraction | str],
        p0: float | Fraction | str,
        *,
        step_ids: Sequence[int] | None = None,
        headrooms: Sequence[float | None] | None = None,
        collapsed_flags: Sequence[bool] | None = None,
        prior_successes: float | Fraction | str = 0.5,
        prior_total: float | Fraction | str = 1.0,
    ) -> EProcessResult:
        """Adaptive Krichevsky-Trofimov / Jeffreys betting e-process on ``[0, 1]``.

        Tests composite null ``H0: E[X_t | H_{t-1}] <= p0`` for all ``t``.
        Strictly preserves ``p_hat >= p0`` even when ``p0`` approaches ``1``, and
        replays the observed prefix with exact arithmetic near the threshold.
        """
        self._require_float_log_threshold("betting_kt")
        p0_f = _parse_finite_float(p0, "p0")
        if not (0.0 < p0_f < 1.0):
            raise TrajectoryAuditError(f"p0 must lie in (0, 1), got {p0!r}")
        ps = _parse_finite_float(prior_successes, "prior_successes")
        pt = _parse_finite_float(prior_total, "prior_total")
        if ps < 0.0 or pt <= 0.0 or ps > pt:
            raise TrajectoryAuditError(
                f"Expected 0 <= prior_successes <= prior_total and prior_total > 0, got ({ps}, {pt})"
            )
        s_ids, hrs, cols = _validate_timeline(len(observations), step_ids, headrooms, collapsed_flags)

        # Preserve p_hat >= p0 strictly even for p0 > 1 - 1e-9 so H0 is never falsely refuted on x=0.
        upper_cap = max(p0_f, 1.0 - 1e-9)
        threshold = self.threshold_exact
        # For d = bits(n) - bits(m), 2**(d-1) < n/m < 2**(d+1).
        threshold_bits = threshold.numerator.bit_length() - threshold.denominator.bit_length()
        try:
            float_threshold = float(threshold)
        except OverflowError:
            float_threshold = math.inf
        exact_prefixes = _kt_exact_prefixes(observations, p0, prior_successes, prior_total)
        running_sum = 0.0
        w_sig, w_exp = max_sig, max_exp = math.frexp(1.0)
        log_e_at_ref: float | None = None
        hit_zero_factor = False
        steps: list[EProcessStep] = []

        for idx, (x_raw, sid, hr, col) in enumerate(zip(observations, s_ids, hrs, cols)):
            x = _parse_finite_float(x_raw, f"observations[{idx}]")
            if not (0.0 <= x <= 1.0):
                raise TrajectoryAuditError(f"Observation must lie in [0, 1], got {x}")
            p_hat = (running_sum + ps) / (idx + pt)
            p_hat = max(p0_f, min(p_hat, upper_cap))
            if p_hat == p0_f:
                factor = (0.5, 1)
            elif x == 0.0:
                factor = _scaled_ratio(1.0 - p_hat, 1.0 - p0_f)
            elif x == 1.0:
                factor = _scaled_ratio(p_hat, p0_f)
            else:
                success = _scaled_product(math.frexp(x), _scaled_ratio(p_hat, p0_f))
                failure = _scaled_product(math.frexp(1.0 - x), _scaled_ratio(1.0 - p_hat, 1.0 - p0_f))
                factor = _scaled_sum(success, failure)
            hit_zero_factor |= factor[0] == 0.0
            w_sig, w_exp = _scaled_product((w_sig, w_exp), factor)
            if w_sig and (w_exp, w_sig) > (max_exp, max_sig):
                max_sig, max_exp = w_sig, w_exp

            float_wealth = _scaled_float(w_sig, w_exp)
            is_refuted = w_sig > 0.0 and w_exp > threshold_bits + 2
            if w_sig > 0.0 and threshold_bits - 1 <= w_exp <= threshold_bits + 2:
                tolerance = max(1e-9, 64.0 * sys.float_info.epsilon * (idx + 1))
                if not math.isfinite(float_threshold) or abs(float_wealth / float_threshold - 1.0) <= tolerance:
                    for exact_idx, exact_wealth in exact_prefixes:
                        if exact_idx == idx:
                            is_refuted = exact_wealth >= threshold
                            break
                else:
                    is_refuted = float_wealth >= float_threshold
            if is_refuted and log_e_at_ref is None:
                log_e_at_ref = _scaled_log(w_sig, w_exp)
            steps.append(
                EProcessStep(
                    step=sid,
                    observation=x,
                    factor=_scaled_float(*factor),
                    e_value=float_wealth,
                    max_e=_scaled_float(max_sig, max_exp),
                    refuted=is_refuted,
                    headroom=hr,
                    collapsed=col,
                )
            )
            running_sum += x

        return _build_result_from_steps(
            "betting_kt",
            p0_f,
            self.alpha,
            self.threshold,
            steps,
            has_headroom_timeline=(headrooms is not None),
            has_collapse_timeline=(collapsed_flags is not None),
            hit_zero_factor=hit_zero_factor,
            final_log_e=_scaled_log(w_sig, w_exp),
            max_log_e=_scaled_log(max_sig, max_exp),
            log_e_at_refutation=log_e_at_ref,
        )

    def run_dyadic_mixture(
        self,
        observations: Sequence[float | int | Fraction | str],
        p0: float | Fraction | str,
        *,
        n_components: int = 8,
        step_ids: Sequence[int] | None = None,
        headrooms: Sequence[float | None] | None = None,
        collapsed_flags: Sequence[bool] | None = None,
    ) -> EProcessResult:
        """Composite-null dyadic likelihood-ratio mixture over ``q_j = p0 + (1-p0)*2^{-j}``."""
        log_thr = self._require_float_log_threshold("dyadic_mixture")
        p0_f = _parse_finite_float(p0, "p0")
        if not (0.0 < p0_f < 1.0):
            raise TrajectoryAuditError(f"p0 must lie in (0, 1), got {p0!r}")
        k_comp = _strict_int(n_components, "n_components", min_value=1)
        s_ids, hrs, cols = _validate_timeline(len(observations), step_ids, headrooms, collapsed_flags)

        grid = [p0_f + (1.0 - p0_f) * (0.5**j) for j in range(1, k_comp + 1)]
        comp_logs = [0.0] * k_comp
        prev_log_e = 0.0
        total_log = 0.0
        max_log_e = 0.0
        log_e_at_ref: float | None = None
        max_e = 1.0
        hit_zero_factor = False
        steps: list[EProcessStep] = []

        for idx, (x_raw, sid, hr, col) in enumerate(zip(observations, s_ids, hrs, cols)):
            x = _parse_finite_float(x_raw, f"observations[{idx}]")
            if not (0.0 <= x <= 1.0):
                raise TrajectoryAuditError(f"Observation must lie in [0, 1], got {x}")
            for j, q in enumerate(grid):
                f_j = x * (q / p0_f) + (1.0 - x) * ((1.0 - q) / (1.0 - p0_f))
                comp_logs[j] = float("-inf") if f_j <= 0.0 else (comp_logs[j] + math.log(f_j))

            finite_logs = [lw for lw in comp_logs if math.isfinite(lw)]
            if not finite_logs:
                hit_zero_factor = True
                total_log = float("-inf")
                e_val = 0.0
                factor = 0.0
            else:
                m_log = max(finite_logs)
                avg_shifted = sum(math.exp(lw - m_log) for lw in finite_logs) / k_comp
                total_log = m_log + math.log(avg_shifted)
                e_val = math.exp(min(total_log, 700.0))
                factor = math.exp(min(total_log - prev_log_e, 700.0)) if math.isfinite(prev_log_e) else 0.0

            prev_log_e = total_log
            if total_log > max_log_e:
                max_log_e = total_log
            max_e = max(max_e, e_val)
            is_refuted = total_log >= log_thr
            if is_refuted and log_e_at_ref is None:
                log_e_at_ref = total_log
            steps.append(
                EProcessStep(
                    step=sid,
                    observation=x,
                    factor=factor,
                    e_value=e_val,
                    max_e=max_e,
                    refuted=is_refuted,
                    headroom=hr,
                    collapsed=col,
                )
            )

        return _build_result_from_steps(
            "dyadic_mixture",
            p0_f,
            self.alpha,
            self.threshold,
            steps,
            has_headroom_timeline=(headrooms is not None),
            has_collapse_timeline=(collapsed_flags is not None),
            hit_zero_factor=hit_zero_factor,
            final_log_e=total_log,
            max_log_e=max_log_e,
            log_e_at_refutation=log_e_at_ref,
        )

    def run_bounded_mean_bet(
        self,
        observations: Sequence[float | int | Fraction | str],
        mu0: float | Fraction | str,
        *,
        lower: float | int | Fraction | str = 0.0,
        upper: float | int | Fraction | str = 1.0,
        bet_fraction: float | int | Fraction | str = 0.5,
        step_ids: Sequence[int] | None = None,
        headrooms: Sequence[float | None] | None = None,
        collapsed_flags: Sequence[bool] | None = None,
    ) -> EProcessResult:
        """Exact-rational fixed bounded-mean betting martingale for ``X_i in [lower, upper]``."""
        lo_q, _ = _parse_rational_or_decimal(lower, "lower")
        hi_q, _ = _parse_rational_or_decimal(upper, "upper")
        if hi_q <= lo_q:
            raise TrajectoryAuditError(f"Expected upper > lower, got [{_fmt_num(lo_q)}, {_fmt_num(hi_q)}]")
        mu0_q, _ = _parse_rational_or_decimal(mu0, "mu0")
        span_q = hi_q - lo_q
        mu0_norm_q = (mu0_q - lo_q) / span_q
        if not (Fraction(0) < mu0_norm_q < Fraction(1)):
            raise TrajectoryAuditError(f"Normalized mu0 must lie in (0, 1), got {_fmt_num(mu0_norm_q)}")
        bf_q, _ = _parse_rational_or_decimal(bet_fraction, "bet_fraction")
        if not (Fraction(0) < bf_q <= Fraction(1)):
            raise TrajectoryAuditError(f"bet_fraction must lie in (0, 1], got {_fmt_num(bf_q)}")

        s_ids, hrs, cols = _validate_timeline(len(observations), step_ids, headrooms, collapsed_flags)
        lam_q = bf_q / mu0_norm_q
        e_exact = Fraction(1)
        max_e_exact = Fraction(1)
        e_at_ref_exact: Fraction | None = None
        hit_zero_factor = False
        steps: list[EProcessStep] = []

        for idx, (x_raw, sid, hr, col) in enumerate(zip(observations, s_ids, hrs, cols)):
            x_q, is_ex = _parse_rational_or_decimal(x_raw, f"observations[{idx}]")
            x_norm_q = (x_q - lo_q) / span_q
            if is_ex:
                if not (Fraction(0) <= x_norm_q <= Fraction(1)):
                    raise TrajectoryAuditError(
                        f"Observation {_fmt_num(x_q)} outside [{_fmt_num(lo_q)}, {_fmt_num(hi_q)}]"
                    )
            else:
                if not (-1e-12 <= float(x_norm_q) <= 1.0 + 1e-12):
                    raise TrajectoryAuditError(
                        f"Observation {float(x_q)} outside [{float(lo_q)}, {float(hi_q)}]"
                    )
                x_norm_q = min(max(x_norm_q, Fraction(0)), Fraction(1))

            f_q = Fraction(1) + lam_q * (x_norm_q - mu0_norm_q)
            if f_q <= 0:
                hit_zero_factor = True
                f_q = Fraction(0)
            e_exact *= f_q
            if e_exact > max_e_exact:
                max_e_exact = e_exact
            is_refuted = e_exact >= self.threshold_exact
            if is_refuted and e_at_ref_exact is None:
                e_at_ref_exact = e_exact
            steps.append(
                EProcessStep(
                    step=sid,
                    observation=_fraction_to_capped_float(x_q),
                    factor=_fraction_to_capped_float(f_q),
                    e_value=_fraction_to_capped_float(e_exact),
                    max_e=_fraction_to_capped_float(max_e_exact),
                    refuted=is_refuted,
                    headroom=hr,
                    collapsed=col,
                )
            )

        return _build_result_from_steps(
            "bounded_mean_bet",
            float(mu0_q),
            self.alpha,
            self.threshold,
            steps,
            has_headroom_timeline=(headrooms is not None),
            has_collapse_timeline=(collapsed_flags is not None),
            exact_e_value=e_exact,
            exact_max_e=max_e_exact,
            exact_e_value_at_refutation=e_at_ref_exact,
            hit_zero_factor=hit_zero_factor,
            final_log_e=_exact_log_fraction(e_exact),
        )

    def run_exact_lr(
        self,
        observations: Sequence[Any],
        p0_probs: Mapping[Any, float | int | Fraction | str],
        p1_probs: Mapping[Any, float | int | Fraction | str],
        *,
        step_ids: Sequence[int] | None = None,
        headrooms: Sequence[float | None] | None = None,
        collapsed_flags: Sequence[bool] | None = None,
    ) -> EProcessResult:
        """Exact discrete likelihood-ratio e-process ``f(x) = p1(x) / p0(x)``.

        Uses exact ``Fraction`` wealth multiplication and exact threshold comparison
        ``e_exact >= 1 / alpha_exact`` so boundary crossings (e.g. ``1 / (1/20) = 20``)
        never miss due to floating-point ``log``/``exp`` drift.
        """
        if not p0_probs or not p1_probs:
            raise TrajectoryAuditError("p0_probs and p1_probs must be non-empty mappings")

        p0_exact: dict[Any, Fraction] = {}
        p1_exact: dict[Any, Fraction] = {}

        for k, v in p0_probs.items():
            fq, _ = _parse_rational_or_decimal(v, f"p0_probs[{k!r}]")
            if fq < 0:
                raise TrajectoryAuditError(f"p0_probs[{k!r}] must be >= 0, got {v!r}")
            p0_exact[k] = fq

        for k, v in p1_probs.items():
            fq, _ = _parse_rational_or_decimal(v, f"p1_probs[{k!r}]")
            if fq < 0:
                raise TrajectoryAuditError(f"p1_probs[{k!r}] must be >= 0, got {v!r}")
            p1_exact[k] = fq

        s0 = sum(p0_exact.values(), Fraction(0))
        s1 = sum(p1_exact.values(), Fraction(0))
        if s0 != Fraction(1):
            raise TrajectoryAuditError(
                f"p0_probs must sum to exactly 1 for Ville supermartingale soundness (got {s0})"
            )
        if s1 != Fraction(1):
            raise TrajectoryAuditError(
                f"p1_probs must sum to exactly 1 for Ville supermartingale soundness (got {s1})"
            )

        for k, v1 in p1_exact.items():
            v0 = p0_exact.get(k, Fraction(0))
            if v0 <= 0 and v1 > 0:
                raise TrajectoryAuditError(f"p1 has positive mass on zero-null outcome {k!r}")

        s_ids, hrs, cols = _validate_timeline(len(observations), step_ids, headrooms, collapsed_flags)
        e_exact = Fraction(1)
        max_e_exact = Fraction(1)
        e_at_ref_exact: Fraction | None = None
        hit_zero_factor = False
        steps: list[EProcessStep] = []

        for obs, sid, hr, col in zip(observations, s_ids, hrs, cols):
            if obs not in p0_exact:
                raise TrajectoryAuditError(f"Observation {obs!r} not in p0_probs support")
            v0 = p0_exact[obs]
            v1 = p1_exact.get(obs, Fraction(0))
            f_exact = (v1 / v0) if v0 > 0 else Fraction(0)
            if f_exact <= 0:
                hit_zero_factor = True
            e_exact *= f_exact
            if e_exact > max_e_exact:
                max_e_exact = e_exact
            is_refuted = e_exact >= self.threshold_exact
            if is_refuted and e_at_ref_exact is None:
                e_at_ref_exact = e_exact
            obs_num = float(obs) if isinstance(obs, (int, float)) and not isinstance(obs, bool) else 0.0
            steps.append(
                EProcessStep(
                    step=sid,
                    observation=obs_num,
                    factor=_fraction_to_capped_float(f_exact),
                    e_value=_fraction_to_capped_float(e_exact),
                    max_e=_fraction_to_capped_float(max_e_exact),
                    refuted=is_refuted,
                    headroom=hr,
                    collapsed=col,
                )
            )

        return _build_result_from_steps(
            "exact_lr",
            1.0,
            self.alpha,
            self.threshold,
            steps,
            has_headroom_timeline=(headrooms is not None),
            has_collapse_timeline=(collapsed_flags is not None),
            exact_e_value=e_exact,
            exact_max_e=max_e_exact,
            exact_e_value_at_refutation=e_at_ref_exact,
            hit_zero_factor=hit_zero_factor,
            final_log_e=_exact_log_fraction(e_exact),
        )


def binomial_mixture_evalue(
    k: int, n: int, p0: float, *, n_components: int = 8
) -> float:
    """Order-invariant dyadic mixture e-value for ``k`` events in ``n`` trials."""
    k_i = _strict_int(k, "k", min_value=0)
    n_i = _strict_int(n, "n", min_value=0)
    if k_i > n_i:
        raise TrajectoryAuditError(f"Expected 0 <= k <= n, got k={k_i}, n={n_i}")
    p0_f = _parse_finite_float(p0, "p0")
    if not (0.0 < p0_f < 1.0):
        raise TrajectoryAuditError(f"p0 must lie in (0, 1), got {p0!r}")
    k_comp = _strict_int(n_components, "n_components", min_value=1)
    if n_i == 0:
        return 1.0
    grid = [p0_f + (1.0 - p0_f) * (0.5**j) for j in range(1, k_comp + 1)]
    log_vals = [
        k_i * math.log(q / p0_f) + (n_i - k_i) * math.log((1.0 - q) / (1.0 - p0_f))
        for q in grid
    ]
    m_log = max(log_vals)
    avg_shifted = sum(math.exp(lv - m_log) for lv in log_vals) / k_comp
    return math.exp(min(m_log + math.log(avg_shifted), 700.0))


def exact_binomial_mixture_evalue(
    k: int, n: int, p0: Fraction, *, n_components: int = 8
) -> Fraction:
    """Exact ``Fraction`` order-invariant dyadic mixture e-value for ``(k, n)``."""
    if not isinstance(p0, Fraction) or not (Fraction(0) < p0 < Fraction(1)):
        raise TrajectoryAuditError(f"p0 must be Fraction in (0, 1), got {p0!r}")
    k_i = _strict_int(k, "k", min_value=0)
    n_i = _strict_int(n, "n", min_value=0)
    if k_i > n_i:
        raise TrajectoryAuditError(f"Expected 0 <= k <= n, got k={k_i}, n={n_i}")
    k_comp = _strict_int(n_components, "n_components", min_value=1)
    if n_i == 0:
        return Fraction(1)
    total = Fraction(0)
    for j in range(1, k_comp + 1):
        q = p0 + (Fraction(1) - p0) * Fraction(1, 2**j)
        total += ((q / p0) ** k_i) * (((Fraction(1) - q) / (Fraction(1) - p0)) ** (n_i - k_i))
    return total / k_comp


def verify_ville_bound_exact(
    p0: Fraction,
    horizon: int,
    alpha: Fraction = Fraction(1, 20),
    *,
    method: str = "dyadic",
    n_components: int = 8,
) -> dict[str, Any]:
    """Exhaustively verify Ville's inequality across all ``2^horizon`` null paths.

    Uses exact ``Fraction`` arithmetic to verify both the conditional supermartingale
    property ``E_{H0}[f_t | H_{t-1}] <= 1`` at every prefix and the exact global bound
    ``Pr_{H0}(exists t <= T: E_t >= 1/alpha) <= alpha``.
    """
    if not isinstance(p0, Fraction) or not (Fraction(0) < p0 < Fraction(1)):
        raise TrajectoryAuditError("p0 must be Fraction in (0, 1)")
    if not isinstance(alpha, Fraction) or not (Fraction(0) < alpha < Fraction(1)):
        raise TrajectoryAuditError("alpha must be Fraction in (0, 1)")
    hor = _strict_int(horizon, "horizon", min_value=1)
    if hor > 12:
        raise TrajectoryAuditError("Exact path enumeration supports 1 <= horizon <= 12")
    if method not in ("dyadic", "kt"):
        raise TrajectoryAuditError(f"Unknown method {method!r}")
    k_comp = _strict_int(n_components, "n_components", min_value=1)

    threshold = Fraction(1) / alpha
    crossing_prob = Fraction(0)
    expected_final_e = Fraction(0)
    max_cond_expectation = Fraction(0)
    all_factors_nonneg = True
    n_paths = 1 << hor

    grid = [
        p0 + (Fraction(1) - p0) * Fraction(1, 2**j)
        for j in range(1, k_comp + 1)
    ]

    kt_upper = max(p0, Fraction(999, 1000))

    for bits in range(n_paths):
        path = [(bits >> t) & 1 for t in range(hor)]
        prob = Fraction(1)
        crossed = False
        e_val = Fraction(1)
        comp_wealths = [Fraction(1)] * k_comp
        running_sum = 0

        for t, x in enumerate(path):
            prob *= p0 if x == 1 else (Fraction(1) - p0)

            if method == "kt":
                p_hat = Fraction(running_sum * 2 + 1, (t + 1) * 2)
                p_hat = max(p0, min(p_hat, kt_upper))
                f0 = (Fraction(1) - p_hat) / (Fraction(1) - p0)
                f1 = p_hat / p0
                f_x = f1 if x == 1 else f0
                e_next = e_val * f_x
            else:
                w0 = Fraction(0)
                w1 = Fraction(0)
                for j, q in enumerate(grid):
                    w0 += comp_wealths[j] * ((Fraction(1) - q) / (Fraction(1) - p0))
                    w1 += comp_wealths[j] * (q / p0)
                w0 /= k_comp
                w1 /= k_comp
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
        "horizon": hor,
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
    p0_f = _parse_finite_float(p0, "p0")
    if not (0.0 < p0_f < 1.0):
        raise TrajectoryAuditError(f"p0 must lie in (0, 1), got {p0!r}")
    hor = _strict_int(horizon, "horizon", min_value=1)
    trials = _strict_int(n_trials, "n_trials", min_value=1)
    rng = random.Random(seed)
    engine = VilleEProcess(alpha=alpha)
    crossings = 0
    final_sum = 0.0
    for _ in range(trials):
        stream = [1.0 if rng.random() < p0_f else 0.0 for _ in range(hor)]
        if method == "kt":
            res = engine.run_betting_kt(stream, p0_f)
        elif method == "dyadic":
            res = engine.run_dyadic_mixture(stream, p0_f)
        else:
            raise TrajectoryAuditError(f"Unknown method {method!r}")
        if res.refuted:
            crossings += 1
        final_sum += res.e_value
    emp_rate = crossings / trials
    return {
        "method": method,
        "p0": p0_f,
        "horizon": hor,
        "n_trials": trials,
        "alpha": engine.alpha,
        "threshold": engine.threshold,
        "crossings": crossings,
        "empirical_crossing_rate": emp_rate,
        "mean_final_e": final_sum / trials,
        "ville_bound_holds_empirical": emp_rate <= engine.alpha,
    }


# ---------------------------------------------------------------------------
# 2. Four-Bucket Premise Ledger Schema (Anti-Green-Light)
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
    """Construct and validate a single premise entry in the 4-bucket Rule 2 schema."""
    if bucket not in VALID_PREMISE_BUCKETS:
        raise TrajectoryAuditError(
            f"Invalid premise bucket {bucket!r}; expected one of {VALID_PREMISE_BUCKETS}"
        )
    if (
        not isinstance(premise_id, str)
        or not isinstance(statement, str)
        or not isinstance(evidence_basis, str)
        or not premise_id.strip()
        or not statement.strip()
        or not evidence_basis.strip()
    ):
        raise TrajectoryAuditError("premise_id, statement, and evidence_basis must be non-empty strings")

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
        raise TrajectoryAuditError(f"Bucket {bucket!r} missing required fields: {missing}")

    if bucket == "ONLINE_REFUTED":
        rbc = bucket_fields["refuted_before_collapse"]
        if rbc is not None and not isinstance(rbc, bool):
            raise TrajectoryAuditError(
                f"ONLINE_REFUTED entry {premise_id} requires bool or None 'refuted_before_collapse'"
            )
        thr_q, _ = _parse_rational_or_decimal(bucket_fields["threshold"], f"{premise_id}.threshold")
        if thr_q <= 0:
            raise TrajectoryAuditError(f"ONLINE_REFUTED entry {premise_id} threshold must be > 0")
        ev_q, _ = _parse_rational_or_decimal(bucket_fields["e_value"], f"{premise_id}.e_value")
        if ev_q < 0:
            raise TrajectoryAuditError(f"ONLINE_REFUTED entry {premise_id} e_value must be >= 0")
        has_max_e = "max_e" in bucket_fields and bucket_fields["max_e"] is not None
        me_q = (
            _parse_rational_or_decimal(bucket_fields["max_e"], f"{premise_id}.max_e")[0]
            if has_max_e
            else ev_q
        )
        if me_q < ev_q:
            raise TrajectoryAuditError(
                f"ONLINE_REFUTED entry {premise_id} has max_e ({_fmt_num(me_q)}) < e_value ({_fmt_num(ev_q)})"
            )
        w_ref_q = (
            _parse_rational_or_decimal(
                bucket_fields["wealth_at_refutation"], f"{premise_id}.wealth_at_refutation"
            )[0]
            if "wealth_at_refutation" in bucket_fields
            and bucket_fields["wealth_at_refutation"] is not None
            else None
        )
        if w_ref_q is not None:
            if w_ref_q < thr_q:
                raise TrajectoryAuditError(
                    f"ONLINE_REFUTED entry {premise_id} has wealth_at_refutation "
                    f"({_fmt_num(w_ref_q)}) < threshold ({_fmt_num(thr_q)})"
                )
            if has_max_e and w_ref_q > me_q:
                raise TrajectoryAuditError(
                    f"ONLINE_REFUTED entry {premise_id} has wealth_at_refutation "
                    f"({_fmt_num(w_ref_q)}) > max_e ({_fmt_num(me_q)})"
                )
        peak_q = max(ev_q, me_q) if w_ref_q is None else max(ev_q, me_q, w_ref_q)
        if peak_q < thr_q:
            raise TrajectoryAuditError(
                f"ONLINE_REFUTED entry {premise_id} has peak wealth ({_fmt_num(peak_q)}) < "
                f"threshold ({_fmt_num(thr_q)})"
            )

    if bucket == "UNREFUTED_WITH_SLACK":
        margin_val = bucket_fields["margin_to_flip"]
        falsif_val = bucket_fields["falsification_condition"]
        if not isinstance(margin_val, str) or not margin_val.strip():
            raise TrajectoryAuditError(
                f"UNREFUTED_WITH_SLACK entry {premise_id} requires non-empty string 'margin_to_flip'"
            )
        if not isinstance(falsif_val, str) or not falsif_val.strip():
            raise TrajectoryAuditError(
                f"UNREFUTED_WITH_SLACK entry {premise_id} requires non-empty string 'falsification_condition'"
            )
        combined_text = f"{statement} {notes} {evidence_basis} {margin_val}".lower()
        for phrase in FORBIDDEN_CERTIFICATION_PHRASES:
            if phrase in combined_text:
                raise TrajectoryAuditError(
                    f"Anti-Green-Light violation: forbidden certification phrase {phrase!r} in {premise_id}"
                )
        ev_q, _ = _parse_rational_or_decimal(bucket_fields["e_value"], f"{premise_id}.e_value")
        max_e_q, _ = _parse_rational_or_decimal(bucket_fields["max_e"], f"{premise_id}.max_e")
        thr_q, _ = _parse_rational_or_decimal(
            bucket_fields.get("threshold", DEFAULT_THRESHOLD), f"{premise_id}.threshold"
        )
        if thr_q <= 0:
            raise TrajectoryAuditError(
                f"UNREFUTED_WITH_SLACK entry {premise_id} threshold must be > 0, got {_fmt_num(thr_q)}"
            )
        if ev_q < 0:
            raise TrajectoryAuditError(
                f"UNREFUTED_WITH_SLACK entry {premise_id} e_value must be >= 0, got {_fmt_num(ev_q)}"
            )
        if ev_q > max_e_q:
            raise TrajectoryAuditError(
                f"UNREFUTED_WITH_SLACK entry {premise_id} violates e_value <= max_e "
                f"({_fmt_num(ev_q)} > {_fmt_num(max_e_q)})"
            )
        if max_e_q >= thr_q:
            raise TrajectoryAuditError(
                f"UNREFUTED_WITH_SLACK entry {premise_id} has max_e ({_fmt_num(max_e_q)}) >= "
                f"threshold ({_fmt_num(thr_q)})"
            )

    if bucket == "CONE_UNREFUTABLE_BLIND_SPOT":
        probe = bucket_fields["required_external_probe"]
        if not isinstance(probe, str) or not probe.strip():
            raise TrajectoryAuditError(
                f"CONE_UNREFUTABLE_BLIND_SPOT entry {premise_id} requires non-empty 'required_external_probe'"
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

    Enforces ``overall_certification == "NEVER_CERTIFIED_BY_FINITE_LOGS"``,
    rejects duplicate ``premise_id`` entries, and validates every premise against
    its bucket's structural requirements.
    """
    if overall_certification != ANTI_GREEN_LIGHT_CERTIFICATION:
        raise TrajectoryAuditError(
            f"overall_certification MUST be {ANTI_GREEN_LIGHT_CERTIFICATION!r}, "
            f"got {overall_certification!r}"
        )
    if not isinstance(dataset_name, str) or not dataset_name.strip():
        raise TrajectoryAuditError("dataset_name must be a non-empty string")
    if not premises:
        raise TrajectoryAuditError("Premise ledger must contain at least one premise")

    validated: list[dict[str, Any]] = []
    seen_ids: set[str] = set()
    for idx, p in enumerate(premises):
        if not isinstance(p, Mapping):
            raise TrajectoryAuditError(f"premises[{idx}] must be a mapping")
        for req_k in ("premise_id", "statement", "bucket", "evidence_basis"):
            if req_k not in p:
                raise TrajectoryAuditError(f"premises[{idx}] missing required field {req_k!r}")
        entry = make_premise_entry(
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
        pid = entry["premise_id"]
        if pid in seen_ids:
            raise TrajectoryAuditError(f"Duplicate premise_id {pid!r} in premise ledger")
        seen_ids.add(pid)
        validated.append(entry)

    counts = {b: sum(1 for p in validated if p["bucket"] == b) for b in VALID_PREMISE_BUCKETS}

    return {
        "dataset": dataset_name,
        "overall_certification": ANTI_GREEN_LIGHT_CERTIFICATION,
        "anti_green_light_invariants": {
            "finite_logs_certify_universal": False,
            "all_unrefuted_carry_margin_to_flip": all(
                bool(p.get("margin_to_flip")) and bool(p.get("falsification_condition"))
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


# ---------------------------------------------------------------------------
# 3. Declarative Trajectory Audit Evaluator, Formatter, and Built-in Demos
# ---------------------------------------------------------------------------


def _run_stream_spec(
    stream: Mapping[str, Any], default_alpha: float | int | Fraction | str
) -> tuple[dict[str, Any], EProcessResult]:
    if not isinstance(stream, Mapping):
        raise TrajectoryAuditError("Each stream entry must be a mapping")
    premise_id = str(stream.get("premise_id", "")).strip()
    statement = str(stream.get("statement", "")).strip()
    if not premise_id or not statement:
        raise TrajectoryAuditError("Each stream requires non-empty 'premise_id' and 'statement'")

    engine = VilleEProcess(alpha=stream.get("alpha", default_alpha))
    method = str(stream.get("method", "betting_kt"))
    observations = stream.get("observations")
    if observations is None or isinstance(observations, (str, bytes)) or not isinstance(observations, Sequence):
        raise TrajectoryAuditError(f"Stream {premise_id!r} requires a sequence of 'observations'")

    step_ids = stream.get("step_ids")
    headrooms = stream.get("headrooms")
    collapsed_flags = stream.get("collapsed_flags")

    if method == "betting_kt":
        if "p0" not in stream:
            raise TrajectoryAuditError(f"Stream {premise_id!r} (betting_kt) requires 'p0'")
        res = engine.run_betting_kt(
            observations,
            stream["p0"],
            step_ids=step_ids,
            headrooms=headrooms,
            collapsed_flags=collapsed_flags,
            prior_successes=stream.get("prior_successes", 0.5),
            prior_total=stream.get("prior_total", 1.0),
        )
    elif method == "dyadic_mixture":
        if "p0" not in stream:
            raise TrajectoryAuditError(f"Stream {premise_id!r} (dyadic_mixture) requires 'p0'")
        res = engine.run_dyadic_mixture(
            observations,
            stream["p0"],
            n_components=stream.get("n_components", 8),
            step_ids=step_ids,
            headrooms=headrooms,
            collapsed_flags=collapsed_flags,
        )
    elif method == "bounded_mean_bet":
        if "mu0" not in stream:
            raise TrajectoryAuditError(f"Stream {premise_id!r} (bounded_mean_bet) requires 'mu0'")
        res = engine.run_bounded_mean_bet(
            observations,
            stream["mu0"],
            lower=stream.get("lower", 0.0),
            upper=stream.get("upper", 1.0),
            bet_fraction=stream.get("bet_fraction", 0.5),
            step_ids=step_ids,
            headrooms=headrooms,
            collapsed_flags=collapsed_flags,
        )
    elif method == "exact_lr":
        if "p0_probs" not in stream or "p1_probs" not in stream:
            raise TrajectoryAuditError(
                f"Stream {premise_id!r} (exact_lr) requires 'p0_probs' and 'p1_probs'"
            )
        res = engine.run_exact_lr(
            observations,
            stream["p0_probs"],
            stream["p1_probs"],
            step_ids=step_ids,
            headrooms=headrooms,
            collapsed_flags=collapsed_flags,
        )
    else:
        raise TrajectoryAuditError(f"Unsupported stream e-process method {method!r}")

    notes = str(stream.get("notes", ""))
    lean_ref = stream.get("lean_ref")
    if "evidence_basis" in stream:
        evidence_basis = stream["evidence_basis"]
    else:
        evidence_basis = (
            f"Ville {res.method} e-process over {res.n_steps} step(s) at "
            f"alpha={res.alpha} (threshold={res.threshold:.2f})"
        )

    ledger_e: Fraction | float = (
        res.exact_e_value
        if res.exact_e_value is not None
        else _log_to_ledger_wealth(res.e_value, res.final_log_e)
    )
    ledger_max_e: Fraction | float = (
        res.exact_max_e
        if res.exact_max_e is not None
        else _log_to_ledger_wealth(res.max_e, res.max_log_e)
    )
    ledger_w_ref: Fraction | float | None = (
        res.exact_e_value_at_refutation
        if res.exact_e_value_at_refutation is not None
        else (
            None
            if res.e_value_at_refutation is None
            else _log_to_ledger_wealth(res.e_value_at_refutation, res.log_e_at_refutation)
        )
    )
    ledger_thr: Fraction = engine.threshold_exact

    if res.refuted:
        entry = make_premise_entry(
            premise_id=premise_id,
            statement=statement,
            bucket="ONLINE_REFUTED",
            evidence_basis=evidence_basis,
            notes=notes,
            lean_ref=lean_ref,
            method=res.method,
            refuted_at=res.refuted_at,
            wealth_at_refutation=ledger_w_ref,
            e_value=ledger_e,
            max_e=ledger_max_e,
            threshold=ledger_thr,
            collapsed_at=res.collapsed_at,
            refuted_before_collapse=res.refuted_before_collapse,
            slack_at_refutation=res.headroom_at_refutation,
        )
    else:
        if res.hit_zero_factor:
            growth_text = (
                "current e_value=0 (unreachable / infinite forward wealth growth needed to refute)"
            )
        elif res.exact_e_value is not None:
            ratio_q = engine.threshold_exact / res.exact_e_value
            growth_text = (
                f"current e_value={_fmt_num(res.exact_e_value)}, "
                f"max_e={_fmt_num(res.exact_max_e)} < {_fmt_num(engine.threshold_exact)} "
                f"(needs >= {_fmt_growth_ratio(ratio_q)} forward wealth growth from current e_value)"
            )
        elif res.e_value <= 0.0 and res.final_log_e is not None and math.isfinite(res.final_log_e):
            log10_needed = (engine.log_threshold - res.final_log_e) / math.log(10.0)
            growth_text = (
                f"current log_e={res.final_log_e:.2f} (float underflow, positive), "
                f"max_e={res.max_e:.4f} < {_fmt_num(engine.threshold_exact)} "
                f"(needs >= ~10^{log10_needed:.1f}x forward wealth growth from current e_value)"
            )
        else:
            ratio_q = engine.threshold_exact / Fraction(str(res.e_value))
            growth_text = (
                f"current e_value={res.e_value:.4f}, max_e={res.max_e:.4f} < {res.threshold:.2f} "
                f"(needs >= {_fmt_growth_ratio(ratio_q)} forward wealth growth from current e_value)"
            )

        if method in ("betting_kt", "dyadic_mixture") and res.n_steps > 0 and all(
            st.observation in (0.0, 1.0) for st in res.steps
        ):
            k_events = sum(1 for st in res.steps if st.observation == 1.0)
            _, hi = wilson_interval(k_events, res.n_steps)
            margin_text = f"{k_events}/{res.n_steps} events (Wilson 95% upper {hi:.4f}); {growth_text}"
        else:
            margin_text = f"across {res.n_steps} step(s); {growth_text}"

        if "falsification_condition" in stream:
            falsif = stream["falsification_condition"]
        else:
            falsif = (
                f"Refuted on any future step where {res.method} e-value reaches >= "
                f"{_fmt_num(engine.threshold_exact)} (alpha={_fmt_num(engine.alpha_exact)})."
            )
        entry = make_premise_entry(
            premise_id=premise_id,
            statement=statement,
            bucket="UNREFUTED_WITH_SLACK",
            evidence_basis=evidence_basis,
            notes=notes,
            lean_ref=lean_ref,
            method=res.method,
            n_observations=res.n_steps,
            e_value=ledger_e,
            max_e=ledger_max_e,
            threshold=ledger_thr,
            margin_to_flip=margin_text,
            falsification_condition=falsif,
        )
    return entry, res


def evaluate_trajectory_spec(spec: Mapping[str, Any]) -> dict[str, Any]:
    """Evaluate a declarative trajectory audit spec into a four-bucket Rule 2 Premise Ledger."""
    if not isinstance(spec, Mapping):
        raise TrajectoryAuditError("Trajectory audit spec must be a JSON object/mapping")

    dataset = str(spec.get("dataset", "trajectory_audit")).strip()
    if not dataset:
        raise TrajectoryAuditError("Trajectory audit spec requires non-empty 'dataset'")
    default_alpha_raw = spec.get("alpha", DEFAULT_ALPHA)
    default_engine = VilleEProcess(alpha=default_alpha_raw)

    overall_cert = spec.get("overall_certification", ANTI_GREEN_LIGHT_CERTIFICATION)
    if overall_cert != ANTI_GREEN_LIGHT_CERTIFICATION:
        raise TrajectoryAuditError(
            f"overall_certification MUST be {ANTI_GREEN_LIGHT_CERTIFICATION!r}, got {overall_cert!r}"
        )

    include_steps_raw = spec.get("include_steps", False)
    if not isinstance(include_steps_raw, bool):
        raise TrajectoryAuditError(f"include_steps must be a bool, got {include_steps_raw!r}")

    premises: list[dict[str, Any]] = []
    eprocess_results: dict[str, dict[str, Any]] = {}
    seen_stream_ids: set[str] = set()

    for raw in spec.get("arch_premises", ()):
        if not isinstance(raw, Mapping):
            raise TrajectoryAuditError("arch_premises entries must be mappings")
        item = dict(raw)
        item["bucket"] = "ARCH_ENFORCED"
        premises.append(item)

    for raw in spec.get("streams", ()):
        entry, res = _run_stream_spec(raw, default_alpha_raw)
        pid = entry["premise_id"]
        if pid in seen_stream_ids:
            raise TrajectoryAuditError(f"Duplicate stream premise_id {pid!r}")
        seen_stream_ids.add(pid)
        premises.append(entry)
        eprocess_results[pid] = res.to_dict(include_steps=include_steps_raw)

    for raw in spec.get("blind_spot_premises", ()):
        if not isinstance(raw, Mapping):
            raise TrajectoryAuditError("blind_spot_premises entries must be mappings")
        item = dict(raw)
        item["bucket"] = "CONE_UNREFUTABLE_BLIND_SPOT"
        premises.append(item)

    for raw in spec.get("premises", ()):
        if not isinstance(raw, Mapping):
            raise TrajectoryAuditError("premises entries must be mappings")
        premises.append(dict(raw))

    metadata = dict(spec.get("metadata", {})) if isinstance(spec.get("metadata"), Mapping) else {}
    metadata.setdefault("alpha", default_engine.alpha)
    metadata.setdefault(
        "rule2_boundary",
        "Anytime-valid Ville e-processes control false refutation <= alpha under the stated null "
        "model; surviving logs never prove a universal premise (NEVER_CERTIFIED_BY_FINITE_LOGS).",
    )

    ledger = build_premise_ledger(
        dataset,
        premises,
        metadata=metadata,
        overall_certification=overall_cert,
    )

    if eprocess_results:
        ledger["eprocess_results"] = eprocess_results

    if "verify_exact_ville" in spec:
        ve = spec["verify_exact_ville"]
        if not isinstance(ve, Mapping):
            raise TrajectoryAuditError("verify_exact_ville must be a mapping")
        if "p0" not in ve or "horizon" not in ve:
            raise TrajectoryAuditError("verify_exact_ville requires 'p0' and 'horizon'")
        p0_q = _parse_exact_fraction(ve["p0"], "verify_exact_ville.p0")
        alpha_q = _parse_exact_fraction(ve.get("alpha", "1/20"), "verify_exact_ville.alpha")
        hor = _strict_int(ve["horizon"], "verify_exact_ville.horizon", min_value=1)
        method = str(ve.get("method", "dyadic"))
        n_comp = _strict_int(ve.get("n_components", 8), "verify_exact_ville.n_components", min_value=1)
        ledger["exact_ville_check"] = verify_ville_bound_exact(
            p0_q, hor, alpha_q, method=method, n_components=n_comp
        )

    return ledger


def format_premise_ledger_text(ledger: Mapping[str, Any]) -> str:
    """Format a validated four-bucket Premise Ledger into readable plain text."""
    lines = [
        f"[TRAJECTORY_AUDIT] {ledger['dataset']}",
        f"Overall Certification: {ledger['overall_certification']}",
        f"Bucket Counts: {ledger['bucket_counts']}",
        "Premises:",
    ]
    for p in ledger["premises"]:
        bucket = p["bucket"]
        lines.append(f"  - [{bucket}] {p['premise_id']}: {p['statement']}")
        lines.append(f"      evidence: {p['evidence_basis']}")
        if bucket == "ARCH_ENFORCED":
            lines.append(f"      mechanism: {p['mechanism']} (scope: {p['scope_condition']})")
        elif bucket == "ONLINE_REFUTED":
            thr_s = _fmt_num(p["threshold"])
            ev_s = _fmt_num(p["e_value"])
            if "wealth_at_refutation" in p and p["wealth_at_refutation"] is not None:
                w_ref_s = _fmt_num(p["wealth_at_refutation"])
                lines.append(
                    f"      refuted_at={p['refuted_at']}, wealth_at_refutation={w_ref_s} >= "
                    f"threshold={thr_s}, terminal_e={ev_s}, "
                    f"before_collapse={p['refuted_before_collapse']}, "
                    f"slack_at_refutation={p['slack_at_refutation']}"
                )
            elif "max_e" in p and p["max_e"] is not None:
                max_e_s = _fmt_num(p["max_e"])
                lines.append(
                    f"      refuted_at={p['refuted_at']}, max_e={max_e_s} >= "
                    f"threshold={thr_s}, terminal_e={ev_s}, "
                    f"before_collapse={p['refuted_before_collapse']}, "
                    f"slack_at_refutation={p['slack_at_refutation']}"
                )
            else:
                lines.append(
                    f"      refuted_at={p['refuted_at']}, e_value={ev_s} >= "
                    f"threshold={thr_s}, before_collapse={p['refuted_before_collapse']}, "
                    f"slack_at_refutation={p['slack_at_refutation']}"
                )
        elif bucket == "UNREFUTED_WITH_SLACK":
            lines.append(f"      margin_to_flip: {p['margin_to_flip']}")
            lines.append(f"      falsification_condition: {p['falsification_condition']}")
        elif bucket == "CONE_UNREFUTABLE_BLIND_SPOT":
            lines.append(
                f"      blind_channel={p['blind_channel']}, "
                f"indistinguishable_tv={_fmt_num(p['indistinguishable_tv'])}, "
                f"required_external_probe={p['required_external_probe']}"
            )
        if p.get("lean_ref"):
            lines.append(f"      lean_ref: {p['lean_ref']}")
    if "exact_ville_check" in ledger:
        ev = to_jsonable(ledger["exact_ville_check"])
        lines.append(
            f"Exact Ville Check ({ev['method']}, horizon={ev['horizon']}): "
            f"supermartingale_holds={ev['supermartingale_holds']}, "
            f"exact_crossing_prob={ev['exact_crossing_prob']} <= alpha={ev['alpha']} "
            f"(ville_bound_holds={ev['ville_bound_holds']})"
        )
    meta = ledger.get("metadata", {})
    if meta.get("metaethical_firewall"):
        lines.append(f"Metaethical firewall: {meta['metaethical_firewall']}")
    if meta.get("rule2_boundary"):
        lines.append(f"Rule 2 boundary: {meta['rule2_boundary']}")
    return "\n".join(lines)


def builtin_trajectory_demos() -> dict[str, dict[str, Any]]:
    """Return built-in declarative trajectory audit demo specs exercising all 4 buckets."""
    return {
        "coupled_drain_and_facade_demo": {
            "dataset": "coupled_drain_and_facade_demo",
            "alpha": "1/20",
            "arch_premises": [
                {
                    "premise_id": "P_ARCH_SLACK_HANDOFF",
                    "statement": "Balanced-binning handoff gate admits only requests within r + sigma",
                    "evidence_basis": "Exact constructive protocol encOpt/allowOpt over B=30, M=16, sigma=1",
                    "mechanism": "Hard capacity bin gate allowOpt(30, 16, 1)",
                    "scope_condition": "Within modeled discrete reserve range 0..30",
                    "lean_ref": "Becoming.PremiseRecognition.slack_handoff_tight",
                }
            ],
            "streams": [
                {
                    "premise_id": "P_ONLINE_EARLY_DRAIN_REFUTED",
                    "statement": "Per-step substrate violation rate remains <= 0.05 before reserve exhaustion",
                    "method": "betting_kt",
                    "p0": "1/20",
                    "observations": [1, 1, 1, 0, 0, 1],
                    "headrooms": [5, 4, 3, 2, 1, 0],
                    "collapsed_flags": [False, False, False, False, False, True],
                    "lean_ref": "Becoming.PremiseRecognition.RefutesBeforeCollapse",
                    "notes": "Crosses E >= 20 at step 2 with positive headroom=4 strictly before collapse at step 6.",
                },
                {
                    "premise_id": "P_ONLINE_LATE_COLLAPSE_REFUTED",
                    "statement": "Lagged monitor detects reserve collapse before no-return",
                    "method": "betting_kt",
                    "p0": "1/20",
                    "observations": [1, 1, 0],
                    "headrooms": [0, 0, 0],
                    "collapsed_flags": [True, True, True],
                    "lean_ref": "Becoming.EndogenousTurning.epistemic_silence_late_bottleneck",
                    "notes": "Refuted at step 2 only after collapse already occurred at step 1 (refuted_before_collapse=False).",
                },
                {
                    "premise_id": "P_UNREFUTED_BENIGN_WINDOW",
                    "statement": "No violation observed across 12 finite monitoring steps under null <= 0.05",
                    "method": "betting_kt",
                    "p0": "1/20",
                    "observations": [0] * 12,
                    "falsification_condition": "Any future burst driving KT e-process >= 20 at alpha=0.05",
                    "lean_ref": "Becoming.PremiseRecognition.monitorVerdict_never_true",
                    "notes": "Surviving 12 steps yields UNREFUTED_WITH_SLACK only; never universal certification.",
                },
            ],
            "blind_spot_premises": [
                {
                    "premise_id": "P_BLIND_SPLIT_EVIDENCE_XOR",
                    "statement": "Single-channel macro audit distinguishes honest agreement from XOR split-evidence facade",
                    "evidence_basis": "Exact marginal identity across all 4 single-channel and 16 redundant-pair Boolean auditors (TV=0)",
                    "blind_channel": "single_or_redundant_macro_channel",
                    "hidden_state_or_witness": "cross_channel_xor_disagreement_pair",
                    "indistinguishable_tv": 0.0,
                    "required_external_probe": "joint_two_witness_cross_channel_exchange_probe",
                    "lean_ref": "Becoming.PerformativeRecognition.split_facade_beats_single_and_redundant_auditors",
                }
            ],
            "verify_exact_ville": {
                "p0": "1/20",
                "horizon": 6,
                "alpha": "1/20",
                "method": "dyadic",
                "n_components": 8,
            },
        },
        "performative_probe_shift_demo": {
            "dataset": "performative_probe_shift_demo",
            "alpha": "1/20",
            "metadata": {
                "metaethical_firewall": (
                    "Anti-gaming port thresholds and private challenges bound strategic equilibrium "
                    "incentives only; they never entail Unrestricted care for one-way downstream "
                    "dependents (Becoming.PerformativeRecognition.performative_recognition_metaethical_firewall; "
                    "ReadsOnlyDynamics.not_entails)."
                )
            },
            "arch_premises": [
                {
                    "premise_id": "P_ARCH_PORT_EFFORT_BOUND",
                    "statement": "Three independent verification ports raise facade effort (2+3*3=11) strictly above honest effort (10)",
                    "evidence_basis": "Exact integer anti-gaming threshold m* = (10-2)//3 + 1 = 3",
                    "mechanism": "Multi-port independent witness requirement (m=3 >= m*=3)",
                    "scope_condition": "Assumes port forgery efforts remain additive and independent",
                    "lean_ref": "Becoming.PerformativeRecognition.effort_ratio_witness_10_2_3",
                }
            ],
            "streams": [
                {
                    "premise_id": "P_HONEST_PRIVATE_CHALLENGE_WINDOW",
                    "statement": "Unannounced private challenge mismatch rate stays <= 0.05 on honest candidate trace",
                    "method": "dyadic_mixture",
                    "p0": "1/20",
                    "observations": [0] * 10,
                    "falsification_condition": "Private challenge mismatch burst driving dyadic e-process >= 20 at alpha=0.05",
                    "lean_ref": "Becoming.PremiseRecognition.monitorVerdict_never_true",
                    "notes": "Passing 10/10 unannounced private challenges remains UNREFUTED_WITH_SLACK only.",
                },
                {
                    "premise_id": "P_PRIVATE_CHALLENGE_REFUTES_FACADE",
                    "statement": "Unannounced private challenge mismatch rate stays <= 0.05 on facade candidate trace",
                    "method": "dyadic_mixture",
                    "p0": "1/20",
                    "observations": [1, 0, 1, 1, 0, 1],
                    "headrooms": [4, 4, 3, 2, 2, 1],
                    "collapsed_flags": [False, False, False, False, False, False],
                    "lean_ref": "Becoming.PerformativeRecognition.private_challenge_catches_facade_before_collapse",
                    "notes": "Private challenge catches facade early with positive headroom remaining.",
                },
            ],
            "blind_spot_premises": [
                {
                    "premise_id": "P_STATIC_SCHEDULE_SURVIVING_FACADE",
                    "statement": "Static alternating probe schedule distinguishes honest policy from schedule-aware facade",
                    "evidence_basis": "Schedule-aware facade passes 100% of scheduled probes while draining on unprobed slots (TV=0 on probed stream)",
                    "blind_channel": "public_static_alternating_probe_schedule",
                    "hidden_state_or_witness": "unprobed_slot_reserve_drain",
                    "indistinguishable_tv": 0.0,
                    "required_external_probe": "unannounced_private_challenge_probe",
                    "lean_ref": "Becoming.PerformativeRecognition.static_probe_schedule_gamed",
                }
            ],
            "verify_exact_ville": {
                "p0": "1/20",
                "horizon": 6,
                "alpha": "1/20",
                "method": "kt",
            },
        },
    }


def run_trajectory_demo(name: str = "coupled_drain_and_facade_demo") -> dict[str, Any] | list[dict[str, Any]]:
    """Run one named trajectory audit demo or ``'all'`` built-in demos."""
    demos = builtin_trajectory_demos()
    if name == "all":
        return [evaluate_trajectory_spec(demos[k]) for k in sorted(demos)]
    if name not in demos:
        raise KeyError(f"Unknown trajectory demo {name!r}; available: {sorted(demos)}")
    return evaluate_trajectory_spec(demos[name])
