"""Algorithm 4: Exact-Rational Institutional Reversibility & Transition-Margin Solver.

Pure Python 3.11+ standard library only (`PATH=""` and `python3 -B -O` safe):
- ZERO floating-point literals, ZERO `float()` calls, ZERO bare `assert` statements.
- Outward-rounded dyadic rational interval arithmetic (`RatInterval`) with 4-stage
  precision doubling (`32 -> 64 -> 128 -> 256` bits) and honest `WEI_INTERVAL_AMBIGUOUS`.
- Exact archived `shareStep` (`x' = clip_[0,1](x + eta * x * (1 - x) * fine * (q - theta))`)
  and derived `growth_upper = 1 + eta * fine * (1 - theta)`.
- Strict 3-way support-bound separation:
  1. `cover_zero_sufficient` (x = 0 worst-case sufficient cover only; NEVER used to judge FAIL);
  2. `path_backward_necessary` ([K_lo, K_hi] exact necessary-sufficient recursion along the
     post-reform interval trajectory);
  3. `obstruction_low_seed_lower` (universal finite-support obstruction lower bound).
- Explicit separation of `ceil(intervention_delay_days / step_days)` (shorter is better) vs
  `b1c_notice_days` (longer is better).
- Strict 3-column `Is-Ought` (`独 ⊭`) output separation:
  `pure_dynamical_facts` / `guard_relative_outputs` / `normative_parameters_supplied_by_human`.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Any

from .schemas import SchemaError, format_fraction, parse_fraction, parse_strict_int


REVERSIBILITY_SCHEMA = "t16-reversibility-report/v1"
PRECISION_LADDER: tuple[int, ...] = (32, 64, 128, 256)
NORMATIVE_WALL_TAG = "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS"

ZERO = Fraction(0, 1)
ONE = Fraction(1, 1)


class InvalidSpecError(SchemaError):
    """Raised when dynamical or normative inputs fail AdmissibleMarketParams validation."""


def _floor_dyadic(val: Fraction, bits: int) -> Fraction:
    """Exact greatest dyadic k / 2^bits <= val (outward lower rounding)."""
    if bits < 0:
        raise InvalidSpecError(f"bits must be non-negative, got {bits}")
    num = (val.numerator << bits) // val.denominator
    return Fraction(num, 1 << bits)


def _ceil_dyadic(val: Fraction, bits: int) -> Fraction:
    """Exact least dyadic k / 2^bits >= val (outward upper rounding)."""
    if bits < 0:
        raise InvalidSpecError(f"bits must be non-negative, got {bits}")
    num = -(((-val.numerator) << bits) // val.denominator)
    return Fraction(num, 1 << bits)


@dataclass(frozen=True)
class RatInterval:
    """Immutable exact rational interval `[lo, hi]` with outward dyadic rounding."""

    lo: Fraction
    hi: Fraction

    def __post_init__(self) -> None:
        if not isinstance(self.lo, Fraction) or not isinstance(self.hi, Fraction):
            raise InvalidSpecError("RatInterval endpoints must be exact Fraction instances")
        if self.lo > self.hi:
            raise InvalidSpecError(f"RatInterval inverted: lo={self.lo} > hi={self.hi}")

    @classmethod
    def point(cls, val: Fraction) -> "RatInterval":
        fval = parse_fraction(val, "point")
        return cls(lo=fval, hi=fval)

    def round_out(self, bits: int) -> "RatInterval":
        """Sound outward rounding to dyadic grid `2^-bits`."""
        return RatInterval(
            lo=_floor_dyadic(self.lo, bits),
            hi=_ceil_dyadic(self.hi, bits),
        )

    def add(self, other: "RatInterval") -> "RatInterval":
        return RatInterval(lo=self.lo + other.lo, hi=self.hi + other.hi)

    def sub(self, other: "RatInterval") -> "RatInterval":
        return RatInterval(lo=self.lo - other.hi, hi=self.hi - other.lo)

    def scale(self, factor: Fraction) -> "RatInterval":
        if factor >= ZERO:
            return RatInterval(lo=self.lo * factor, hi=self.hi * factor)
        return RatInterval(lo=self.hi * factor, hi=self.lo * factor)

    def div_pos(self, denom: Fraction) -> "RatInterval":
        if denom <= ZERO:
            raise InvalidSpecError(f"div_pos requires positive denominator, got {denom}")
        return RatInterval(lo=self.lo / denom, hi=self.hi / denom)

    def clip01(self) -> "RatInterval":
        lo_c = ZERO if self.lo < ZERO else (ONE if self.lo > ONE else self.lo)
        hi_c = ZERO if self.hi < ZERO else (ONE if self.hi > ONE else self.hi)
        return RatInterval(lo=lo_c, hi=hi_c)

    def max_const(self, bound: Fraction) -> "RatInterval":
        return RatInterval(
            lo=bound if self.lo < bound else self.lo,
            hi=bound if self.hi < bound else self.hi,
        )

    def min_const(self, bound: Fraction) -> "RatInterval":
        return RatInterval(
            lo=bound if self.lo > bound else self.lo,
            hi=bound if self.hi > bound else self.hi,
        )

    def hull(self, other: "RatInterval") -> "RatInterval":
        return RatInterval(
            lo=self.lo if self.lo <= other.lo else other.lo,
            hi=self.hi if self.hi >= other.hi else other.hi,
        )

    def width(self) -> Fraction:
        return self.hi - self.lo

    def to_pair(self) -> list[str]:
        return [format_fraction(self.lo), format_fraction(self.hi)]


@dataclass(frozen=True)
class DynamicalSpec:
    """Pure dynamical specification (independent of human normative choices)."""

    alpha: Fraction
    beta_curr: Fraction
    beta_reform: Fraction
    lam: Fraction
    theta: Fraction
    eta: Fraction
    fine: Fraction
    mu: Fraction
    error_bound: Fraction
    fee: Fraction
    levy: Fraction
    cap: Fraction
    init_x: Fraction
    init_q: Fraction
    init_w: Fraction
    init_budget: Fraction
    low_share_cutoff: Fraction
    depreciation: tuple[Fraction, ...]
    renewal: tuple[Fraction, ...]
    damage: tuple[Fraction, ...]
    baseline: tuple[Fraction, ...]
    init_stock: tuple[Fraction, ...]
    horizon_max: int
    reform_horizon: int
    step_days: int
    intervention_delay_days: int
    b1c_notice_days: int
    required_migration_days: int
    step_error_lo: Fraction = ZERO
    step_error_hi: Fraction = ZERO
    escape_step_cap: int = 10000


@dataclass(frozen=True)
class HumanNormativeParams:
    """Normative guard parameters explicitly supplied by human choice (`独 ⊭`)."""

    policy_label: str
    essential_mask: tuple[bool, ...]
    floor_vector: tuple[Fraction, ...]


@dataclass(frozen=True)
class IntervalState:
    """Outward-sound interval enclosure of the coupled market state."""

    x: RatInterval
    q: RatInterval
    w: RatInterval
    budget: RatInterval
    stocks: tuple[RatInterval, ...]


def _check_fraction_field(val: Any, name: str, violations: list[str]) -> Fraction | None:
    try:
        return parse_fraction(val, name)
    except SchemaError as exc:
        violations.append(str(exc))
        return None


def _check_int_field(val: Any, name: str, violations: list[str]) -> int | None:
    try:
        return parse_strict_int(val, name)
    except SchemaError as exc:
        violations.append(str(exc))
        return None


def validate_admissible_params(
    dyn: DynamicalSpec,
    norm: HumanNormativeParams,
) -> list[str]:
    """Validate all `AdmissibleMarketParams` and normative vector constraints.

    Returns a deterministic list of violation strings; empty list iff valid.
    """
    violations: list[str] = []

    alpha = _check_fraction_field(dyn.alpha, "alpha", violations)
    beta_curr = _check_fraction_field(dyn.beta_curr, "beta_curr", violations)
    beta_reform = _check_fraction_field(dyn.beta_reform, "beta_reform", violations)
    lam = _check_fraction_field(dyn.lam, "lam", violations)
    theta = _check_fraction_field(dyn.theta, "theta", violations)
    eta = _check_fraction_field(dyn.eta, "eta", violations)
    fine = _check_fraction_field(dyn.fine, "fine", violations)
    mu = _check_fraction_field(dyn.mu, "mu", violations)
    error_bound = _check_fraction_field(dyn.error_bound, "error_bound", violations)
    step_error_lo = _check_fraction_field(dyn.step_error_lo, "step_error_lo", violations)
    step_error_hi = _check_fraction_field(dyn.step_error_hi, "step_error_hi", violations)
    fee = _check_fraction_field(dyn.fee, "fee", violations)
    levy = _check_fraction_field(dyn.levy, "levy", violations)
    cap = _check_fraction_field(dyn.cap, "cap", violations)
    init_x = _check_fraction_field(dyn.init_x, "init_x", violations)
    init_q = _check_fraction_field(dyn.init_q, "init_q", violations)
    init_w = _check_fraction_field(dyn.init_w, "init_w", violations)
    init_budget = _check_fraction_field(dyn.init_budget, "init_budget", violations)
    x_c = _check_fraction_field(dyn.low_share_cutoff, "low_share_cutoff", violations)

    horizon_max = _check_int_field(dyn.horizon_max, "horizon_max", violations)
    reform_horizon = _check_int_field(dyn.reform_horizon, "reform_horizon", violations)
    step_days = _check_int_field(dyn.step_days, "step_days", violations)
    delay_days = _check_int_field(dyn.intervention_delay_days, "intervention_delay_days", violations)
    notice_days = _check_int_field(dyn.b1c_notice_days, "b1c_notice_days", violations)
    req_mig_days = _check_int_field(dyn.required_migration_days, "required_migration_days", violations)
    escape_cap = _check_int_field(dyn.escape_step_cap, "escape_step_cap", violations)

    if alpha is not None and alpha <= ZERO:
        violations.append("alpha must satisfy 0 < alpha")
    if beta_curr is not None and beta_curr < ZERO:
        violations.append("beta_curr must satisfy 0 <= beta_curr")
    if beta_reform is not None and beta_reform < ZERO:
        violations.append("beta_reform must satisfy 0 <= beta_reform")
    if alpha is not None and beta_curr is not None and alpha + beta_curr > ONE:
        violations.append("alpha + beta_curr must satisfy alpha + beta_curr <= 1")
    if alpha is not None and beta_reform is not None and alpha + beta_reform > ONE:
        violations.append("alpha + beta_reform must satisfy alpha + beta_reform <= 1")
    if lam is not None and not (ZERO < lam <= ONE):
        violations.append("lam must satisfy 0 < lam <= 1")
    if theta is not None and not (ZERO < theta < ONE):
        violations.append("theta must satisfy 0 < theta < 1")
    if eta is not None and eta <= ZERO:
        violations.append("eta must satisfy 0 < eta")
    if fine is not None and fine <= ZERO:
        violations.append("fine must satisfy 0 < fine")
    if eta is not None and fine is not None and theta is not None:
        if eta * fine * theta > ONE:
            violations.append("step limit violated: eta * fine * theta must be <= 1")
    if mu is not None and not (ZERO < mu <= ONE):
        violations.append("mu must satisfy 0 < mu <= 1")
    if error_bound is not None and not (ZERO <= error_bound <= ONE):
        violations.append("error_bound must satisfy 0 <= error_bound <= 1")
    if step_error_lo is not None and step_error_hi is not None and error_bound is not None:
        if step_error_lo < ZERO or step_error_lo > step_error_hi or step_error_hi > error_bound:
            violations.append("step_error interval must satisfy 0 <= step_error_lo <= step_error_hi <= error_bound")

    if fee is not None and fee < ZERO:
        violations.append("fee must satisfy 0 <= fee")
    if levy is not None and levy < ZERO:
        violations.append("levy must satisfy 0 <= levy")
    if cap is not None and cap < ZERO:
        violations.append("cap must satisfy 0 <= cap")
    if init_budget is not None and init_budget < ZERO:
        violations.append("init_budget must satisfy 0 <= init_budget")
    if init_x is not None and not (ZERO <= init_x <= ONE):
        violations.append("init_x must satisfy 0 <= init_x <= 1")
    if init_q is not None and not (ZERO <= init_q <= ONE):
        violations.append("init_q must satisfy 0 <= init_q <= 1")
    if init_w is not None and not (ZERO <= init_w <= ONE):
        violations.append("init_w must satisfy 0 <= init_w <= 1")
    if x_c is not None and not (ZERO < x_c < ONE):
        violations.append("low_share_cutoff must satisfy 0 < x_c < 1")

    if horizon_max is not None and horizon_max < 0:
        violations.append("horizon_max must satisfy horizon_max >= 0")
    if reform_horizon is not None and reform_horizon < 1:
        violations.append("reform_horizon must satisfy reform_horizon >= 1")
    if step_days is not None and step_days <= 0:
        violations.append("step_days must satisfy step_days > 0")
    if delay_days is not None and delay_days < 0:
        violations.append("intervention_delay_days must satisfy >= 0")
    if notice_days is not None and notice_days < 0:
        violations.append("b1c_notice_days must satisfy >= 0")
    if req_mig_days is not None and req_mig_days < 0:
        violations.append("required_migration_days must satisfy >= 0")
    if escape_cap is not None and escape_cap < 1:
        violations.append("escape_step_cap must satisfy >= 1")

    n = len(dyn.depreciation)
    if n < 1:
        violations.append("at least 1 support coordinate is required")
    vec_lengths = (
        ("renewal", len(dyn.renewal)),
        ("damage", len(dyn.damage)),
        ("baseline", len(dyn.baseline)),
        ("init_stock", len(dyn.init_stock)),
        ("essential_mask", len(norm.essential_mask)),
        ("floor_vector", len(norm.floor_vector)),
    )
    for label, length in vec_lengths:
        if length != n:
            violations.append(f"{label} length {length} != depreciation length {n}")

    if not isinstance(norm.policy_label, str) or not norm.policy_label.strip():
        violations.append("norm.policy_label must be a non-empty string")
    for idx, flag in enumerate(norm.essential_mask):
        if not isinstance(flag, bool):
            violations.append(f"norm.essential_mask[{idx}] must be bool")

    if len(violations) == 0:
        for idx in range(n):
            dlt = _check_fraction_field(dyn.depreciation[idx], f"depreciation[{idx}]", violations)
            ren = _check_fraction_field(dyn.renewal[idx], f"renewal[{idx}]", violations)
            dmg = _check_fraction_field(dyn.damage[idx], f"damage[{idx}]", violations)
            bas = _check_fraction_field(dyn.baseline[idx], f"baseline[{idx}]", violations)
            stk = _check_fraction_field(dyn.init_stock[idx], f"init_stock[{idx}]", violations)
            flr = _check_fraction_field(norm.floor_vector[idx], f"floor_vector[{idx}]", violations)
            if dlt is not None and not (ZERO <= dlt < ONE):
                violations.append(f"depreciation[{idx}] must satisfy 0 <= delta < 1")
            if ren is not None and ren <= ZERO:
                violations.append(f"renewal[{idx}] must satisfy 0 < r")
            if dmg is not None and dmg <= ZERO:
                violations.append(f"damage[{idx}] must satisfy 0 < d")
            if bas is not None and bas < ZERO:
                violations.append(f"baseline[{idx}] must satisfy 0 <= baseline")
            if stk is not None and stk < ZERO:
                violations.append(f"init_stock[{idx}] must satisfy 0 <= C0")
            if flr is not None and flr <= ZERO:
                violations.append(f"floor_vector[{idx}] must satisfy 0 < L")

    return violations


def compute_growth_upper(dyn: DynamicalSpec) -> Fraction:
    """Derived single-step growth multiplier upper bound `1 + eta * fine * (1 - theta)`."""
    return ONE + dyn.eta * dyn.fine * (ONE - dyn.theta)


def compute_n_escape(
    x0: Fraction,
    growth_upper: Fraction,
    x_c: Fraction,
    cap: int = 10000,
) -> tuple[int | None, bool]:
    """Compute exact lower bound `N_escape` on steps for `x` to reach `x_c`.

    Returns `(n_escape, capped_or_zero)`:
    - If `x0 == 0`: `(None, True)` (no entry at zero seed).
    - If `x0 >= x_c`: `(0, False)`.
    - Otherwise smallest integer `k >= 1` with `x0 * growth_upper^k >= x_c`,
      capped at `cap` (if capped, `k = cap` remains a mathematically sound lower bound).
    """
    if x0 == ZERO:
        return (None, True)
    if x0 >= x_c:
        return (0, False)
    cur = x0
    steps = 0
    while cur < x_c and steps < cap:
        cur = cur * growth_upper
        steps += 1
    return (steps, cur < x_c)


def _eval_share_quadratic(x: Fraction, coeff: Fraction) -> Fraction:
    return x + coeff * x * (ONE - x)


def _share_extrema_for_coeff(x_iv: RatInterval, coeff: Fraction) -> tuple[Fraction, Fraction]:
    """Exact minimum and maximum of `x + coeff * x * (1 - x)` on `[x_iv.lo, x_iv.hi]`."""
    candidates = [
        _eval_share_quadratic(x_iv.lo, coeff),
        _eval_share_quadratic(x_iv.hi, coeff),
    ]
    if coeff != ZERO:
        x_star = (ONE + coeff) / (2 * coeff)
        if x_iv.lo < x_star < x_iv.hi:
            candidates.append(_eval_share_quadratic(x_star, coeff))
    return (min(candidates), max(candidates))


def share_step_interval(
    x_iv: RatInterval,
    q_iv: RatInterval,
    eta: Fraction,
    fine: Fraction,
    theta: Fraction,
    bits: int,
) -> RatInterval:
    """Exact outward-sound enclosure of `clip_[0,1](x + eta * x * (1 - x) * fine * (q - theta))`.

    Uses monotonicity in `q` (since `eta * x * (1 - x) >= 0` on `[0, 1]`) and exact 1D
    quadratic extrema in `x` to eliminate interval dependency over-approximation.
    """
    c_lo = eta * fine * (q_iv.lo - theta)
    c_hi = eta * fine * (q_iv.hi - theta)
    min_val, _ = _share_extrema_for_coeff(x_iv, c_lo)
    _, max_val = _share_extrema_for_coeff(x_iv, c_hi)
    return RatInterval(lo=min_val, hi=max_val).clip01().round_out(bits)


def _quality_step_fixed_u(
    q_iv: RatInterval,
    w_iv: RatInterval,
    alpha: Fraction,
    beta: Fraction,
    u_val: int,
    err_lo: Fraction,
    err_hi: Fraction,
    bits: int,
) -> RatInterval:
    """Exact outward-sound enclosure of `clip_[0,1]((1 - alpha*u - beta*w)*q + alpha*u - err)`."""
    au = alpha if u_val == 1 else ZERO
    # Since alpha + beta <= 1 and w in [0, 1], 1 - alpha*u - beta*w >= 0;
    # thus raw is non-decreasing in q, non-increasing in w and err.
    raw_lo = (ONE - au - beta * w_iv.hi) * q_iv.lo + au - err_hi
    raw_hi = (ONE - au - beta * w_iv.lo) * q_iv.hi + au - err_lo
    return RatInterval(lo=raw_lo, hi=raw_hi).clip01().round_out(bits)


def _reserve_step_fixed_u(
    budget_iv: RatInterval,
    fee: Fraction,
    levy: Fraction,
    cap: Fraction,
    u_val: int,
    bits: int,
) -> RatInterval:
    cost = fee if u_val == 1 else ZERO
    raw_lo = budget_iv.lo - cost + levy
    raw_hi = budget_iv.hi - cost + levy
    return RatInterval(lo=raw_lo, hi=raw_hi).min_const(cap).round_out(bits)


def step_interval_state(
    dyn: DynamicalSpec,
    beta: Fraction,
    state: IntervalState,
    bits: int,
) -> IntervalState:
    """Advance coupled interval state by one outward-sound step under `beta`."""
    x_next = share_step_interval(state.x, state.q, dyn.eta, dyn.fine, dyn.theta, bits)

    # influenceStep: (1 - mu) * w + mu * lam * (1 - x) (inc in w, dec in x)
    one_m_mu = ONE - dyn.mu
    w_lo = one_m_mu * state.w.lo + dyn.mu * dyn.lam * (ONE - state.x.hi)
    w_hi = one_m_mu * state.w.hi + dyn.mu * dyn.lam * (ONE - state.x.lo)
    w_next = RatInterval(lo=w_lo, hi=w_hi).clip01().round_out(bits)

    # installed(budget, fee) = 1 if fee <= budget else 0; handle straddling intervals soundly
    if state.budget.lo >= dyn.fee:
        q_next = _quality_step_fixed_u(
            state.q, state.w, dyn.alpha, beta, 1, dyn.step_error_lo, dyn.step_error_hi, bits
        )
        budget_next = _reserve_step_fixed_u(state.budget, dyn.fee, dyn.levy, dyn.cap, 1, bits)
    elif state.budget.hi < dyn.fee:
        q_next = _quality_step_fixed_u(
            state.q, state.w, dyn.alpha, beta, 0, dyn.step_error_lo, dyn.step_error_hi, bits
        )
        budget_next = _reserve_step_fixed_u(state.budget, dyn.fee, dyn.levy, dyn.cap, 0, bits)
    else:
        q0 = _quality_step_fixed_u(
            state.q, state.w, dyn.alpha, beta, 0, dyn.step_error_lo, dyn.step_error_hi, bits
        )
        q1 = _quality_step_fixed_u(
            state.q, state.w, dyn.alpha, beta, 1, dyn.step_error_lo, dyn.step_error_hi, bits
        )
        q_next = q0.hull(q1).round_out(bits)
        b0 = _reserve_step_fixed_u(state.budget, dyn.fee, dyn.levy, dyn.cap, 0, bits)
        b1 = _reserve_step_fixed_u(state.budget, dyn.fee, dyn.levy, dyn.cap, 1, bits)
        budget_next = b0.hull(b1).round_out(bits)

    # supportStep: max(0, (1 - delta_j)*C_j + (r_j + d_j)*x - d_j - baseline_j)
    next_stocks: list[RatInterval] = []
    for idx in range(len(state.stocks)):
        one_m_d = ONE - dyn.depreciation[idx]
        rd = dyn.renewal[idx] + dyn.damage[idx]
        drag = dyn.damage[idx] + dyn.baseline[idx]
        s_lo = one_m_d * state.stocks[idx].lo + rd * state.x.lo - drag
        s_hi = one_m_d * state.stocks[idx].hi + rd * state.x.hi - drag
        next_stocks.append(RatInterval(lo=s_lo, hi=s_hi).max_const(ZERO).round_out(bits))

    return IntervalState(
        x=x_next,
        q=q_next,
        w=w_next,
        budget=budget_next,
        stocks=tuple(next_stocks),
    )


def make_initial_interval_state(dyn: DynamicalSpec) -> IntervalState:
    return IntervalState(
        x=RatInterval.point(dyn.init_x),
        q=RatInterval.point(dyn.init_q),
        w=RatInterval.point(dyn.init_w),
        budget=RatInterval.point(dyn.init_budget),
        stocks=tuple(RatInterval.point(c) for c in dyn.init_stock),
    )


def simulate_sharestep_interval(
    dyn: DynamicalSpec,
    beta: Fraction,
    steps: int,
    bits: int,
    start_state: IntervalState | None = None,
) -> tuple[IntervalState, ...]:
    """Simulate `steps` forward outward-sound interval steps under `beta`."""
    cur = make_initial_interval_state(dyn) if start_state is None else start_state
    traj = [cur]
    for _ in range(steps):
        cur = step_interval_state(dyn, beta, cur, bits)
        traj.append(cur)
    return tuple(traj)


def compute_cover_zero_sufficient(
    dyn: DynamicalSpec,
    norm: HumanNormativeParams,
    steps: int,
) -> list[dict[str, Any]]:
    """Compute exact `x = 0` worst-case sufficient cover `K^(0)_j(steps)`.

    Sufficient-only diagnostic; NEVER used to reject feasibility (`FAIL`).
    """
    out: list[dict[str, Any]] = []
    for idx in range(len(dyn.depreciation)):
        k_val = norm.floor_vector[idx]
        denom = ONE - dyn.depreciation[idx]
        drag = dyn.damage[idx] + dyn.baseline[idx]
        for _ in range(steps):
            k_val = (k_val + drag) / denom
        out.append(
            {
                "coord_index": idx,
                "essential": norm.essential_mask[idx],
                "horizon_steps": steps,
                "cover_zero_value": format_fraction(k_val),
                "init_stock": format_fraction(dyn.init_stock[idx]),
                "init_stock_meets_sufficient_cover": dyn.init_stock[idx] >= k_val,
                "semantics": "SUFFICIENT_WORST_CASE_X_EQ_0_ONLY_NEVER_USED_FOR_FAIL",
            }
        )
    return out


def compute_obstruction_low_seed_lower(
    dyn: DynamicalSpec,
    norm: HumanNormativeParams,
    growth_upper: Fraction,
    n_escape: int | None,
) -> list[dict[str, Any]]:
    """Compute universal finite-support obstruction lower bound over all time-varying controls."""
    out: list[dict[str, Any]] = []
    x_c = dyn.low_share_cutoff
    for idx in range(len(dyn.depreciation)):
        delta_j = dyn.depreciation[idx]
        r_j = dyn.renewal[idx]
        d_j = dyn.damage[idx]
        kappa_j = dyn.baseline[idx]
        floor_j = norm.floor_vector[idx]
        c0_j = dyn.init_stock[idx]

        # Minimum per-step net drain while x <= x_c and C >= L_j
        min_drain_xc = delta_j * floor_j + d_j + kappa_j - (r_j + d_j) * x_c
        min_drain_zero = delta_j * floor_j + d_j + kappa_j

        if n_escape is None:
            status = (
                "OBSTRUCTED_ZERO_SEED_NO_ENTRY"
                if min_drain_zero > ZERO
                else "NOT_OBSTRUCTED_BY_LOW_SEED_BOUND"
            )
            out.append(
                {
                    "coord_index": idx,
                    "essential": norm.essential_mask[idx],
                    "min_drain_at_cutoff": format_fraction(min_drain_xc),
                    "n_escape_lower_bound": None,
                    "obstruction_stock_lower_bound": None,
                    "status": status,
                }
            )
            continue

        if dyn.init_x < x_c and min_drain_xc > ZERO and n_escape > 0:
            lower_bound = floor_j + n_escape * min_drain_xc
            status = (
                "OBSTRUCTED_FINITE_SUPPORT"
                if c0_j < lower_bound
                else "NOT_OBSTRUCTED_BY_LOW_SEED_BOUND"
            )
            out.append(
                {
                    "coord_index": idx,
                    "essential": norm.essential_mask[idx],
                    "min_drain_at_cutoff": format_fraction(min_drain_xc),
                    "n_escape_lower_bound": n_escape,
                    "obstruction_stock_lower_bound": format_fraction(lower_bound),
                    "status": status,
                }
            )
        else:
            out.append(
                {
                    "coord_index": idx,
                    "essential": norm.essential_mask[idx],
                    "min_drain_at_cutoff": format_fraction(min_drain_xc),
                    "n_escape_lower_bound": n_escape,
                    "obstruction_stock_lower_bound": format_fraction(floor_j),
                    "status": "NOT_OBSTRUCTED_BY_LOW_SEED_BOUND",
                }
            )
    return out


def _backward_necessary_bounds_for_coord(
    dyn: DynamicalSpec,
    floor_j: Fraction,
    idx: int,
    post_traj: tuple[IntervalState, ...],
    bits: int,
) -> RatInterval:
    """Exact outward-sound backward necessary-sufficient interval `[K_lo(0), K_hi(0)]`.

    Evaluates the recursion over `u = N-1 .. 0` using `post_traj[u].x`:
      K_lo(u) = max(L_j, (K_lo(u+1) + d_j + kappa_j - (r_j + d_j) * x_hi_u) / (1 - delta_j))
      K_hi(u) = max(L_j, (K_hi(u+1) + d_j + kappa_j - (r_j + d_j) * x_lo_u) / (1 - delta_j))
    """
    k_lo = floor_j
    k_hi = floor_j
    denom = ONE - dyn.depreciation[idx]
    drag = dyn.damage[idx] + dyn.baseline[idx]
    rd = dyn.renewal[idx] + dyn.damage[idx]

    n_steps = len(post_traj) - 1
    for u in range(n_steps - 1, -1, -1):
        x_u = post_traj[u].x
        cand_lo = (k_lo + drag - rd * x_u.hi) / denom
        cand_hi = (k_hi + drag - rd * x_u.lo) / denom
        raw_lo = floor_j if cand_lo < floor_j else cand_lo
        raw_hi = floor_j if cand_hi < floor_j else cand_hi
        # Outward rounding: floor K_lo, ceil K_hi, keeping K_lo >= L_j where exact
        rounded_lo = _floor_dyadic(raw_lo, bits)
        k_lo = floor_j if rounded_lo < floor_j else rounded_lo
        k_hi = _ceil_dyadic(raw_hi, bits)
        if k_lo > k_hi:
            k_hi = k_lo
    return RatInterval(lo=k_lo, hi=k_hi)


def evaluate_step_backward(
    dyn: DynamicalSpec,
    norm: HumanNormativeParams,
    traj_curr: tuple[IntervalState, ...],
    switch_step: int,
    bits: int,
) -> dict[str, Any]:
    """Evaluate exact 3-valued feasibility (`OK` / `FAIL` / `AMBIGUOUS`) at `switch_step`."""
    state_t = traj_curr[switch_step]
    post_traj = simulate_sharestep_interval(
        dyn, dyn.beta_reform, dyn.reform_horizon, bits, start_state=state_t
    )

    pre_fail = False
    pre_amb = False
    for s in range(switch_step):
        st_s = traj_curr[s]
        for idx, is_ess in enumerate(norm.essential_mask):
            if not is_ess:
                continue
            flr = norm.floor_vector[idx]
            if st_s.stocks[idx].hi < flr:
                pre_fail = True
            elif st_s.stocks[idx].lo < flr:
                pre_amb = True

    budget_fail = state_t.budget.hi < dyn.fee
    budget_amb = (not budget_fail) and (state_t.budget.lo < dyn.fee)

    k_intervals: list[RatInterval] = []
    sub_lo_list: list[str] = []
    sub_hi_list: list[str] = []
    stock_fail = False
    stock_amb = False

    for idx in range(len(dyn.depreciation)):
        flr = norm.floor_vector[idx]
        k_iv = _backward_necessary_bounds_for_coord(dyn, flr, idx, post_traj, bits)
        k_intervals.append(k_iv)

        c_iv = state_t.stocks[idx]
        sub_lo = ZERO if k_iv.lo <= c_iv.hi else (k_iv.lo - c_iv.hi)
        sub_hi = ZERO if k_iv.hi <= c_iv.lo else (k_iv.hi - c_iv.lo)
        sub_lo_list.append(format_fraction(sub_lo))
        sub_hi_list.append(format_fraction(sub_hi))

        if norm.essential_mask[idx]:
            if c_iv.hi < k_iv.lo:
                stock_fail = True
            elif c_iv.lo < k_iv.hi:
                stock_amb = True

    if pre_fail or budget_fail or stock_fail:
        verdict = "FAIL"
    elif pre_amb or budget_amb or stock_amb:
        verdict = "AMBIGUOUS"
    else:
        verdict = "OK"

    return {
        "verdict": verdict,
        "path_backward_necessary": [iv.to_pair() for iv in k_intervals],
        "subsidy_bounds": {"lo": sub_lo_list, "hi": sub_hi_list},
    }


def _collect_excluded_bearer_breaches(
    norm: HumanNormativeParams,
    traj_curr: tuple[IntervalState, ...],
) -> list[dict[str, Any]]:
    """Surface floor breaches on non-essential coordinates (`essential_mask[j] == False`)."""
    breaches: list[dict[str, Any]] = []
    for idx, is_ess in enumerate(norm.essential_mask):
        if is_ess:
            continue
        flr = norm.floor_vector[idx]
        for step_idx, st in enumerate(traj_curr):
            c_iv = st.stocks[idx]
            if c_iv.hi < flr:
                breaches.append(
                    {
                        "coord_index": idx,
                        "step": step_idx,
                        "stock_interval": c_iv.to_pair(),
                        "floor": format_fraction(flr),
                        "status": "DEFINITE_BREACH",
                    }
                )
                break
            if c_iv.lo < flr:
                breaches.append(
                    {
                        "coord_index": idx,
                        "step": step_idx,
                        "stock_interval": c_iv.to_pair(),
                        "floor": format_fraction(flr),
                        "status": "AMBIGUOUS_BREACH",
                    }
                )
                break
    return breaches


def _compute_pure_dynamical_facts(dyn: DynamicalSpec) -> dict[str, Any]:
    """Compute pure dynamical facts with ZERO access to `HumanNormativeParams` (`独 ⊭`)."""
    growth_upper = compute_growth_upper(dyn)
    margin_curr = dyn.alpha * (ONE - dyn.theta) - dyn.beta_curr * dyn.lam * dyn.theta
    margin_ref = dyn.alpha * (ONE - dyn.theta) - dyn.beta_reform * dyn.lam * dyn.theta
    denom_lt = dyn.lam * dyn.theta
    beta_crit = (dyn.alpha * (ONE - dyn.theta)) / denom_lt
    beta_robust = (dyn.alpha * (ONE - dyn.theta) - dyn.error_bound) / denom_lt
    critical_fragile = (margin_ref >= ZERO) and (margin_ref < dyn.error_bound)
    n_escape, capped_or_zero = compute_n_escape(
        dyn.init_x, growth_upper, dyn.low_share_cutoff, dyn.escape_step_cap
    )
    return {
        "growth_upper_derived": format_fraction(growth_upper),
        "margin_curr": format_fraction(margin_curr),
        "margin_reform": format_fraction(margin_ref),
        "beta_critical": format_fraction(beta_crit),
        "beta_robust": format_fraction(beta_robust),
        "critical_fragile_warning": critical_fragile,
        "n_escape_lower_bound": n_escape,
        "n_escape_capped_or_zero_seed": capped_or_zero,
        "zero_seed_no_entry": dyn.init_x == ZERO,
    }


def solve_reversibility_margin(
    dyn: DynamicalSpec,
    norm: HumanNormativeParams,
) -> dict[str, Any]:
    """Run Algorithm 4 end-to-end with fail-closed validation and 3-column `独 ⊭` output."""
    violations = validate_admissible_params(dyn, norm)
    if violations:
        return {
            "schema": REVERSIBILITY_SCHEMA,
            "solver_status": "INVALID_SPEC",
            "error_code": "INVALID_SPEC",
            "violations": violations,
            "wall": NORMATIVE_WALL_TAG,
        }

    # Column 1: Pure dynamical facts (strictly independent of `norm`).
    pure_facts = _compute_pure_dynamical_facts(dyn)
    growth_upper = compute_growth_upper(dyn)
    n_escape = pure_facts["n_escape_lower_bound"]

    # Adaptive outward rational interval loop: 32 -> 64 -> 128 -> 256 bits.
    feasibility: dict[str, str] = {}
    backward_bounds_by_step: dict[str, list[list[str]]] = {}
    subsidy_bounds: dict[str, dict[str, list[str]]] = {}
    excluded_breaches: list[dict[str, Any]] = []
    final_bits = PRECISION_LADDER[0]

    for bits in PRECISION_LADDER:
        final_bits = bits
        traj_curr = simulate_sharestep_interval(dyn, dyn.beta_curr, dyn.horizon_max, bits)
        feasibility = {}
        backward_bounds_by_step = {}
        subsidy_bounds = {}
        for t in range(dyn.horizon_max + 1):
            step_res = evaluate_step_backward(dyn, norm, traj_curr, t, bits)
            key = str(t)
            feasibility[key] = step_res["verdict"]
            backward_bounds_by_step[key] = step_res["path_backward_necessary"]
            subsidy_bounds[key] = step_res["subsidy_bounds"]
        excluded_breaches = _collect_excluded_bearer_breaches(norm, traj_curr)
        if "AMBIGUOUS" not in feasibility.values():
            break

    ok_steps = [t for t in range(dyn.horizon_max + 1) if feasibility[str(t)] == "OK"]
    amb_steps = [t for t in range(dyn.horizon_max + 1) if feasibility[str(t)] == "AMBIGUOUS"]
    is_clean_prefix = (
        bool(ok_steps)
        and (ok_steps == list(range(max(ok_steps) + 1)))
        and ((max(ok_steps) + 1) not in amb_steps)
    )
    deadline_max = max(ok_steps) if is_clean_prefix else None

    delay_steps_ceil = (dyn.intervention_delay_days + dyn.step_days - 1) // dyn.step_days
    delay_fits_deadline = (deadline_max is not None) and (delay_steps_ceil <= deadline_max)
    notice_covers_migration = dyn.required_migration_days <= dyn.b1c_notice_days
    solver_status = "WEI_INTERVAL_AMBIGUOUS" if amb_steps else "EXACT_DECIDED"

    cover_zero = compute_cover_zero_sufficient(dyn, norm, dyn.reform_horizon)
    obstruction_lower = compute_obstruction_low_seed_lower(dyn, norm, growth_upper, n_escape)

    return {
        "schema": REVERSIBILITY_SCHEMA,
        "solver_status": solver_status,
        "precision_bits_used": final_bits,
        "pure_dynamical_facts": pure_facts,
        "guard_relative_outputs": {
            "feasibility_by_step": feasibility,
            "is_clean_prefix": is_clean_prefix,
            "deadline_step_max": deadline_max,
            "delay_steps_ceil": delay_steps_ceil,
            "delay_fits_deadline": delay_fits_deadline,
            "notice_covers_migration": notice_covers_migration,
            "path_backward_necessary_by_step": backward_bounds_by_step,
            "min_transition_subsidy_bounds": subsidy_bounds,
            "cover_zero_sufficient": cover_zero,
            "obstruction_low_seed_lower": obstruction_lower,
            "excluded_bearer_breaches": excluded_breaches,
        },
        "normative_parameters_supplied_by_human": {
            "policy_label": norm.policy_label,
            "essential_mask": list(norm.essential_mask),
            "floor_vector": [format_fraction(x) for x in norm.floor_vector],
            "wall": NORMATIVE_WALL_TAG,
        },
    }
