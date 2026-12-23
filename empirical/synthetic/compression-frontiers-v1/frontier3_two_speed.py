"""Frontier 3: Two-Speed Compression Dynamics simulator (author-built-synthetic).

Pure Python 3 standard library only (`fractions.Fraction`, `int`, deterministic
seeded RNG). Safe under `python3 -B -O` (zero bare `assert` statements).

Compares 5 policies across 4 regimes corresponding directly to the Lean theorems
in `Dao.Core.Communication.TwoSpeedCompression`:
- `P1_PureOpaqueBleached`: fast cache (`c_fast`), no unpack path.
- `P2_PureCompositional`: evaluates slow compositional backbone (`c_slow`) every step.
- `P3_ReactiveTwoSpeed`: fast cache (`c_fast`), unpacks (`c_unpack`) only on overt mismatch.
- `P4_ProactiveAuditTwoSpeed`: fast cache (`c_fast`), unpacks on overt mismatch and proactively
  every `p` steps using retained provenance DAG for local repair.
- `P5_RandomUnpackControl`: same rule as `P4` with exact same scheduled unpack budget over the
  horizon, but uniformly randomized audit step placement (strong null control).

Regimes:
1. `stationary`: no shifts. `P1` cheapest; `P4` beats `P2` by amortized margin.
2. `overt_periodic`: periodic overt shifts (long dwell `L`). `P3` and `P4` both beat `P1` and `P2`.
3. `masked_drain`: hidden reserve erosion invisible to fast cache until deadline `M`, inside
   the sandwich `c_unpack < M * (c_slow - c_fast)`. `P1` and `P3` both collapse; `P4` survives
   and beats `P2` and `P5_RandomUnpackControl`.
4. `short_deadline_boundary`: `M * (c_slow - c_fast) <= c_unpack`. `P4` loses to (or ties at
   exact equality) `P2_PureCompositional`, validating `shortDeadlineForcesPureSlow`.

Note: Exports deterministic simulation and scoring functions only; does NOT write
`RESULTS.md` or execute final held-out scoring.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import random
from typing import Dict, FrozenSet, List, Mapping, Sequence, Tuple

PROVENANCE = "author-built-synthetic"

POLICIES: Tuple[str, ...] = (
    "P1_PureOpaqueBleached",
    "P2_PureCompositional",
    "P3_ReactiveTwoSpeed",
    "P4_ProactiveAuditTwoSpeed",
    "P5_RandomUnpackControl",
)


@dataclass(frozen=True)
class ProvenanceDAG:
    """Acyclic vocabulary mapping handle -> tuple of child definitions (empty = root)."""

    defs: Mapping[str, Tuple[str, ...]]

    def rests_on(self, handle: str, target: str) -> bool:
        """Return True iff `target` lies in the transitive dependency cone of `handle`."""
        stack = [handle]
        seen: set[str] = set()
        while stack:
            node = stack.pop()
            if node == target:
                return True
            if node in seen:
                continue
            seen.add(node)
            for child in self.defs.get(node, ()):
                if child not in seen:
                    stack.append(child)
        return False

    def handles(self) -> Tuple[str, ...]:
        return tuple(self.defs.keys())

    def affected_handles(self, drifted_roots: FrozenSet[str]) -> Tuple[str, ...]:
        """Handles whose `RestsOn` cone intersects `drifted_roots`."""
        return tuple(
            h for h in self.defs.keys()
            if any(self.rests_on(h, r) for r in drifted_roots)
        )

    def local_repair_cost(self, drifted_roots: FrozenSet[str], unit_cost: Fraction) -> Fraction:
        return unit_cost * len(self.affected_handles(drifted_roots))

    def opaque_full_table_repair_cost(self, unit_cost: Fraction) -> Fraction:
        return unit_cost * len(self.defs)


def default_provenance_dag() -> ProvenanceDAG:
    """Three independent root branches with shared derived handles (8 nodes total)."""
    return ProvenanceDAG(
        defs={
            "r_alpha": (),
            "r_beta": (),
            "r_gamma": (),
            "h_a1": ("r_alpha",),
            "h_a2": ("h_a1",),
            "h_b1": ("r_beta",),
            "h_g1": ("r_gamma",),
            "h_bg": ("h_b1", "h_g1"),
        }
    )


@dataclass(frozen=True)
class RegimeConfig:
    """Parameters defining one synthetic evaluation regime (exact `int` costs)."""

    name: str
    horizon: int
    c_fast: int
    c_slow: int
    c_unpack: int
    c_repair_unit: int
    dwell_L: int
    deadline_M: int
    floor: int
    p_fail_overt: int
    p_breach_masked: int
    overt_shift_steps: Tuple[Tuple[int, FrozenSet[str]], ...]
    masked_drain_rate: int
    audit_period_p: int | None = None

    def effective_audit_period(self) -> int:
        """Theorem-derived audit period `p`: uses explicit override or `max(1, deadline_M)`."""
        if self.audit_period_p is not None:
            return self.audit_period_p
        return max(1, self.deadline_M)

    def sandwich_margin(self) -> int:
        """`M * (c_slow - c_fast) - c_unpack`; positive iff caching window is non-empty."""
        return self.deadline_M * (self.c_slow - self.c_fast) - self.c_unpack

    def caching_window_open(self) -> bool:
        """Matches `auditWindowExistsIff`: `c_unpack < M * (c_slow - c_fast)`."""
        return self.c_unpack < self.deadline_M * (self.c_slow - self.c_fast)


@dataclass(frozen=True)
class PolicyOutcome:
    """Exact `Fraction` cost ledger and viability summary for one policy run."""

    policy: str
    regime: str
    seed: int
    horizon: int
    audit_period: int
    fast_cost: Fraction
    slow_cost: Fraction
    unpack_cost: Fraction
    repair_cost: Fraction
    penalty_cost: Fraction
    total_cost: Fraction
    unpack_count: int
    repair_touches: int
    overt_failures: int
    masked_breaches: int
    min_reserve: int
    survived: bool
    provenance: str = PROVENANCE

    def component_sum(self) -> Fraction:
        return (
            self.fast_cost
            + self.slow_cost
            + self.unpack_cost
            + self.repair_cost
            + self.penalty_cost
        )

    def is_cost_conserved(self) -> bool:
        return self.component_sum() == self.total_cost


def default_regimes() -> Tuple[RegimeConfig, ...]:
    """Canonical 4 regimes matching the Frontier 3 specification."""
    overt_events = tuple(
        (step, frozenset({"r_alpha"}))
        for step in (30, 60, 90, 120, 150, 180, 210)
    )
    return (
        RegimeConfig(
            name="stationary",
            horizon=240,
            c_fast=1,
            c_slow=5,
            c_unpack=8,
            c_repair_unit=1,
            dwell_L=240,
            deadline_M=12,
            floor=1,
            p_fail_overt=40,
            p_breach_masked=500,
            overt_shift_steps=(),
            masked_drain_rate=0,
            audit_period_p=12,
        ),
        RegimeConfig(
            name="overt_periodic",
            horizon=240,
            c_fast=1,
            c_slow=5,
            c_unpack=8,
            c_repair_unit=1,
            dwell_L=30,
            deadline_M=30,
            floor=1,
            p_fail_overt=40,
            p_breach_masked=500,
            overt_shift_steps=overt_events,
            masked_drain_rate=0,
            audit_period_p=10,
        ),
        RegimeConfig(
            name="masked_drain",
            horizon=240,
            c_fast=1,
            c_slow=5,
            c_unpack=8,
            c_repair_unit=1,
            dwell_L=240,
            deadline_M=12,
            floor=1,
            p_fail_overt=40,
            p_breach_masked=500,
            overt_shift_steps=(),
            masked_drain_rate=1,
            audit_period_p=12,
        ),
        RegimeConfig(
            name="short_deadline_boundary",
            horizon=240,
            c_fast=1,
            c_slow=5,
            c_unpack=8,
            c_repair_unit=1,
            dwell_L=240,
            deadline_M=1,
            floor=1,
            p_fail_overt=40,
            p_breach_masked=500,
            overt_shift_steps=(),
            masked_drain_rate=1,
            audit_period_p=1,
        ),
    )


def proactive_audit_steps(horizon: int, period: int) -> Tuple[int, ...]:
    """0-based step indices where proactive audit fires (last step of each `p`-step window)."""
    if horizon <= 0:
        return ()
    if period <= 0:
        raise ValueError(f"audit period must be >= 1, got {period}")
    return tuple(t for t in range(horizon) if (t + 1) % period == 0)


def random_audit_steps(horizon: int, count: int, seed: int) -> FrozenSet[int]:
    """Sample exactly `count` distinct audit indices uniformly from `range(horizon)`."""
    if count <= 0 or horizon <= 0:
        return frozenset()
    if count >= horizon:
        return frozenset(range(horizon))
    rng = random.Random(seed)
    return frozenset(rng.sample(range(horizon), count))


def simulate_policy(
    regime: RegimeConfig,
    policy: str,
    seed: int = 0,
    dag: ProvenanceDAG | None = None,
) -> PolicyOutcome:
    """Run one deterministic online simulation of `policy` on `regime`."""
    if policy not in POLICIES:
        raise ValueError(f"unknown policy: {policy}")
    if regime.horizon < 0:
        raise ValueError(f"horizon must be >= 0, got {regime.horizon}")
    if regime.c_fast >= regime.c_slow:
        raise ValueError("regime must satisfy c_fast < c_slow")

    prov = dag if dag is not None else default_provenance_dag()
    c_fast = Fraction(regime.c_fast)
    c_slow = Fraction(regime.c_slow)
    c_unpack = Fraction(regime.c_unpack)
    c_repair_unit = Fraction(regime.c_repair_unit)
    p_fail_overt = Fraction(regime.p_fail_overt)
    p_breach_masked = Fraction(regime.p_breach_masked)

    period = regime.effective_audit_period()
    p4_steps = frozenset(proactive_audit_steps(regime.horizon, period))
    if policy == "P5_RandomUnpackControl":
        scheduled_audits = random_audit_steps(regime.horizon, len(p4_steps), seed)
    elif policy == "P4_ProactiveAuditTwoSpeed":
        scheduled_audits = p4_steps
    else:
        scheduled_audits = frozenset()

    shift_map: Dict[int, FrozenSet[str]] = {}
    for step_idx, roots in regime.overt_shift_steps:
        shift_map[step_idx] = shift_map.get(step_idx, frozenset()) | roots

    init_reserve = regime.floor + regime.deadline_M
    reserve = init_reserve
    min_reserve = reserve
    drifted_roots: set[str] = set()

    fast_cost = Fraction(0)
    slow_cost = Fraction(0)
    unpack_cost = Fraction(0)
    repair_cost = Fraction(0)
    penalty_cost = Fraction(0)
    unpack_count = 0
    repair_touches = 0
    overt_failures = 0
    masked_breaches = 0

    for t in range(regime.horizon):
        new_shift = shift_map.get(t)
        if new_shift:
            drifted_roots.update(new_shift)

        # Hidden drain erodes reserve before an end-of-step audit completes.
        if regime.masked_drain_rate > 0:
            reserve = reserve - regime.masked_drain_rate
            if reserve < min_reserve:
                min_reserve = reserve

        overt_mismatch = len(drifted_roots) > 0
        did_unpack = False
        did_slow_eval = False

        if policy == "P1_PureOpaqueBleached":
            fast_cost += c_fast
        elif policy == "P2_PureCompositional":
            slow_cost += c_slow
            did_slow_eval = True
        elif policy == "P3_ReactiveTwoSpeed":
            fast_cost += c_fast
            if overt_mismatch:
                unpack_cost += c_unpack
                unpack_count += 1
                did_unpack = True
        elif policy in ("P4_ProactiveAuditTwoSpeed", "P5_RandomUnpackControl"):
            fast_cost += c_fast
            if t in scheduled_audits or overt_mismatch:
                unpack_cost += c_unpack
                unpack_count += 1
                did_unpack = True

        # Handle overt shift penalties or local provenance repair.
        if did_slow_eval or did_unpack:
            if drifted_roots:
                affected = prov.affected_handles(frozenset(drifted_roots))
                repair_cost += c_repair_unit * len(affected)
                repair_touches += len(affected)
                drifted_roots.clear()
        else:
            if overt_mismatch:
                penalty_cost += p_fail_overt
                overt_failures += 1

        # Handle masked-drain reserve viability (matches Lean `preAuditSafe`).
        if regime.masked_drain_rate > 0:
            if reserve < regime.floor:
                penalty_cost += p_breach_masked
                masked_breaches += 1
                # Reset after breach so multi-breach counts remain comparable across horizon.
                reserve = init_reserve
            elif did_slow_eval or did_unpack:
                # Exact slow-backbone inspection detects hidden drain and restores headroom.
                reserve = init_reserve

    total_cost = fast_cost + slow_cost + unpack_cost + repair_cost + penalty_cost
    survived = (overt_failures == 0 and masked_breaches == 0)
    return PolicyOutcome(
        policy=policy,
        regime=regime.name,
        seed=seed,
        horizon=regime.horizon,
        audit_period=period if policy in ("P4_ProactiveAuditTwoSpeed", "P5_RandomUnpackControl") else 0,
        fast_cost=fast_cost,
        slow_cost=slow_cost,
        unpack_cost=unpack_cost,
        repair_cost=repair_cost,
        penalty_cost=penalty_cost,
        total_cost=total_cost,
        unpack_count=unpack_count,
        repair_touches=repair_touches,
        overt_failures=overt_failures,
        masked_breaches=masked_breaches,
        min_reserve=min_reserve,
        survived=survived,
    )


def evaluate_regime(
    regime: RegimeConfig,
    seeds: Sequence[int] = (0,),
    dag: ProvenanceDAG | None = None,
) -> Dict[str, List[PolicyOutcome]]:
    """Evaluate all 5 policies across `seeds` on a single regime."""
    return {
        policy: [simulate_policy(regime, policy, seed=s, dag=dag) for s in seeds]
        for policy in POLICIES
    }


def summarize_outcomes(outcomes: Sequence[PolicyOutcome]) -> Dict[str, object]:
    """Aggregate exact `Fraction` means and survival rates across seeds."""
    n = len(outcomes)
    if n == 0:
        raise ValueError("cannot summarize empty outcome sequence")
    first = outcomes[0]
    mean_total = sum((o.total_cost for o in outcomes), Fraction(0)) / n
    mean_unpack_count = sum((Fraction(o.unpack_count) for o in outcomes), Fraction(0)) / n
    mean_breaches = sum((Fraction(o.masked_breaches) for o in outcomes), Fraction(0)) / n
    mean_overt = sum((Fraction(o.overt_failures) for o in outcomes), Fraction(0)) / n
    survival_rate = sum((Fraction(1) if o.survived else Fraction(0) for o in outcomes), Fraction(0)) / n
    all_conserved = all(o.is_cost_conserved() for o in outcomes)
    return {
        "policy": first.policy,
        "regime": first.regime,
        "n_seeds": n,
        "mean_total_cost": mean_total,
        "mean_unpack_count": mean_unpack_count,
        "mean_masked_breaches": mean_breaches,
        "mean_overt_failures": mean_overt,
        "survival_rate": survival_rate,
        "all_cost_conserved": all_conserved,
    }


def score_regimes(
    regimes: Sequence[RegimeConfig] | None = None,
    seeds: Sequence[int] = tuple(range(16)),
    dag: ProvenanceDAG | None = None,
) -> Dict[str, Dict[str, Dict[str, object]]]:
    """Deterministic multi-regime scorer returning exact `Fraction` summaries."""
    chosen = regimes if regimes is not None else default_regimes()
    results: Dict[str, Dict[str, Dict[str, object]]] = {}
    for regime in chosen:
        per_policy = evaluate_regime(regime, seeds=seeds, dag=dag)
        results[regime.name] = {
            policy: summarize_outcomes(outcomes)
            for policy, outcomes in per_policy.items()
        }
    return results


def exact_window_advantage(c_fast: int, c_slow: int, c_unpack: int, period: int) -> Fraction:
    """Exact per-window cost difference: `p * c_slow - (p * c_fast + c_unpack)`."""
    return Fraction(period * c_slow - (period * c_fast + c_unpack))
