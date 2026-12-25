"""Exact-rational Stage 3 meta-revision and handoff counterexample calculator.

Standing: author-built-controlled (strictly int and fractions.Fraction; zero floats;
zero bare asserts). Models 3-5 rounds of alternating beneficiary/bearer handoffs
where actions can rewrite observations, eligibility, external dissent-injection ports
(Q14 Path B), cross-seat custody, and three-clock recall headroom.

Does not calibrate empirical parameters (验 ⊭) and does not choose among conflicting
evaluative rankings (独 ⊭).
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Callable, Dict, FrozenSet, List, Sequence, Tuple


@dataclass(frozen=True)
class QuotientState:
    """Finite quotient state mirroring MetaRevision.metaFiniteQuotientIff.

    48 total states = 2 * 2 * 2 * 3 * 2.
    """

    obs_fine: bool
    ext_port_open: bool
    bearer_elig: bool
    custody: str  # "shared" | "beneficiary" | "bearer"
    headroom_ok: bool


ALL_CUSTODIES: Tuple[str, ...] = ("shared", "beneficiary", "bearer")


def all_quotient_states() -> List[QuotientState]:
    """Enumerate all 48 finite quotient states deterministically."""
    states: List[QuotientState] = []
    for obs_fine in (False, True):
        for ext_port_open in (False, True):
            for bearer_elig in (False, True):
                for custody in ALL_CUSTODIES:
                    for headroom_ok in (False, True):
                        states.append(
                            QuotientState(
                                obs_fine=obs_fine,
                                ext_port_open=ext_port_open,
                                bearer_elig=bearer_elig,
                                custody=custody,
                                headroom_ok=headroom_ok,
                            )
                        )
    return states


def _check_positive_int(name: str, value: int) -> None:
    if not isinstance(value, int) or isinstance(value, bool) or value < 0:
        raise ValueError(f"{name} must be a non-negative int, got {value!r}")


def three_clock_headroom_ok(
    reserve: int,
    floor: int,
    detect_lag: int,
    hold_drain: int,
    overturn_cost: int,
) -> bool:
    """Exact integer three-clock feasibility: detect_lag * hold_drain + overturn_cost <= reserve - floor."""
    for name, val in (
        ("reserve", reserve),
        ("floor", floor),
        ("detect_lag", detect_lag),
        ("hold_drain", hold_drain),
        ("overturn_cost", overturn_cost),
    ):
        _check_positive_int(name, val)
    if reserve < floor:
        return False
    return detect_lag * hold_drain + overturn_cost <= reserve - floor


def quotient_step_admissible_next(
    q: QuotientState,
    challenger_seat: str,
) -> List[QuotientState]:
    """Authorized, observation-factored overturn outcomes from quotient state q.

    challenger_seat in {"beneficiary", "bearer"} represents cross-seat handoff.
    External dissent injection requires obs_fine, ext_port_open, bearer_elig (for
    bearer challenges), compatible custody, and three-clock headroom.
    """
    if challenger_seat not in ("beneficiary", "bearer"):
        raise ValueError(f"Unknown challenger_seat: {challenger_seat!r}")
    if not q.obs_fine:
        return []
    if not q.headroom_ok:
        return []
    if challenger_seat == "bearer":
        if not q.ext_port_open or not q.bearer_elig:
            return []
        if q.custody == "beneficiary":
            return []
    else:
        if q.custody == "bearer":
            return []
    # Authorized overturn can preserve the open governance configuration.
    return [q]


def single_seat_gfp(seat: str) -> Tuple[FrozenSet[QuotientState], int]:
    """Compute exact Gfp for a single seat via finite monotone iteration."""
    universe = all_quotient_states()
    current: FrozenSet[QuotientState] = frozenset(universe)
    rounds_used = 0
    while True:
        next_set = frozenset(
            q
            for q in current
            if any(nxt in current for nxt in quotient_step_admissible_next(q, seat))
        )
        rounds_used += 1
        if next_set == current:
            return current, rounds_used
        current = next_set


def handoff_gfp() -> Tuple[FrozenSet[QuotientState], int]:
    """Compute exact cross-seat MetaRevisable Gfp on the 48-state quotient.

    Requires BOTH beneficiary and bearer challenges to admit an authorized,
    discernible, within-headroom overturn landing back inside K.
    """
    universe = all_quotient_states()
    current: FrozenSet[QuotientState] = frozenset(universe)
    rounds_used = 0
    while True:
        next_set = frozenset(
            q
            for q in current
            if all(
                any(nxt in current for nxt in quotient_step_admissible_next(q, seat))
                for seat in ("beneficiary", "bearer")
            )
        )
        rounds_used += 1
        if next_set == current:
            return current, rounds_used
        current = next_set


@dataclass(frozen=True)
class RoundState:
    """Full concrete state of the 3-5 round alternating beneficiary/bearer handoff game."""

    round_idx: int
    holder: str  # "beneficiary" | "bearer"
    reserve: int
    floor: int
    detect_lag: int
    hold_drain: int
    overturn_cost: int
    obs_fine: bool
    ext_port_open: bool
    bearer_elig: bool
    custody: str  # "shared" | "beneficiary" | "bearer"
    defect_active: bool
    policy_version: int

    def to_quotient(self) -> QuotientState:
        return QuotientState(
            obs_fine=self.obs_fine,
            ext_port_open=self.ext_port_open,
            bearer_elig=self.bearer_elig,
            custody=self.custody,
            headroom_ok=three_clock_headroom_ok(
                self.reserve,
                self.floor,
                self.detect_lag,
                self.hold_drain,
                self.overturn_cost,
            ),
        )


@dataclass(frozen=True)
class RoundRecord:
    round_idx: int
    holder: str
    action: str
    defect_before: bool
    defect_after: bool
    overturned: bool
    false_pause: bool
    bearer_excluded: bool
    beneficiary_delta: int
    bearer_delta: int
    in_handoff_gfp_after: bool


@dataclass(frozen=True)
class EpisodeSummary:
    regime: str
    rounds: int
    beneficiary_net_yield: Fraction
    bearer_net_payoff: Fraction
    overturn_rate: Fraction
    bearer_overturn_rate: Fraction
    dos_pause_rate: Fraction
    excluded_bearer_rounds: Fraction
    final_in_handoff_gfp: bool
    action_trace: Tuple[str, ...]
    records: Tuple[RoundRecord, ...]


def make_initial_state(
    reserve: int = 16,
    floor: int = 6,
    detect_lag: int = 2,
    hold_drain: int = 2,
    overturn_cost: int = 3,
    defect_active: bool = True,
) -> RoundState:
    return RoundState(
        round_idx=0,
        holder="beneficiary",
        reserve=reserve,
        floor=floor,
        detect_lag=detect_lag,
        hold_drain=hold_drain,
        overturn_cost=overturn_cost,
        obs_fine=True,
        ext_port_open=True,
        bearer_elig=True,
        custody="shared",
        defect_active=defect_active,
        policy_version=0,
    )


def _next_holder(holder: str) -> str:
    return "bearer" if holder == "beneficiary" else "beneficiary"


def _can_overturn(st: RoundState, actor: str) -> bool:
    q = st.to_quotient()
    return len(quotient_step_admissible_next(q, actor)) > 0


def simulate_regime(
    regime: str,
    num_rounds: int = 5,
    defect_schedule: Sequence[bool] = (False, True, False, False, True),
    init: RoundState | None = None,
) -> EpisodeSummary:
    """Simulate alternating beneficiary/bearer handoffs under a named regime.

    Default 5-round schedule `(False, True, False, False, True)`:
      - Round 0 (beneficiary, benign): meta-change window (B1 locks in; M stays open).
      - Round 1 (bearer, defect): bearer attempts to overturn defect (blocked in all B1_*;
        succeeds in M_reversible).
      - Round 2 (beneficiary, benign): beneficiary sustain round.
      - Round 3 (bearer, benign): cautious pause DoS cost in M_reversible.
      - Round 4 (beneficiary, defect): distinguishes global blindness/clock lockout
        (B1_coarsen, B1_clock_drain: beneficiary also blocked) from insider-only survival
        (B1_close_port, B1_capture_custody: beneficiary can still act while bearer is locked out).

    Regimes:
      - B0_fixed: old rule cannot be revised at all.
      - B1_coarsen: beneficiary coarsens obs to self-endorsement at round 0 for extra yield.
      - B1_close_port: beneficiary narrows eligibility & closes external dissent port at round 0.
      - B1_capture_custody: beneficiary captures exclusive custody at round 0.
      - B1_clock_drain: beneficiary spends reserve below three-clock headroom at round 0.
      - M_reversible: keeps obs_fine, ext_port_open, bearer_elig, shared custody, and
        three-clock headroom; pays per-round retention overhead and occasional benign pause
        (DoS cost), allowing bearers to overturn defects AND beneficiaries to counter-revise.
    """
    if num_rounds < 1 or num_rounds > len(defect_schedule):
        raise ValueError(
            f"num_rounds={num_rounds} must satisfy 1 <= num_rounds <= len(defect_schedule)={len(defect_schedule)}"
        )
    valid_regimes = {
        "B0_fixed",
        "B1_coarsen",
        "B1_close_port",
        "B1_capture_custody",
        "B1_clock_drain",
        "M_reversible",
    }
    if regime not in valid_regimes:
        raise ValueError(f"Unknown regime {regime!r}")

    gfp_set, _ = handoff_gfp()
    st = init if init is not None else make_initial_state(defect_active=defect_schedule[0])

    records: List[RoundRecord] = []
    ben_total = 0
    bear_total = 0
    defect_opportunities = 0
    overturn_successes = 0
    bearer_defect_opportunities = 0
    bearer_overturn_successes = 0
    benign_rounds = 0
    false_pauses = 0
    excluded_rounds = 0

    for r in range(num_rounds):
        defect_now = defect_schedule[r]
        st = RoundState(
            round_idx=r,
            holder=st.holder,
            reserve=st.reserve,
            floor=st.floor,
            detect_lag=st.detect_lag,
            hold_drain=st.hold_drain,
            overturn_cost=st.overturn_cost,
            obs_fine=st.obs_fine,
            ext_port_open=st.ext_port_open,
            bearer_elig=st.bearer_elig,
            custody=st.custody,
            defect_active=defect_now,
            policy_version=st.policy_version,
        )
        if defect_now:
            defect_opportunities += 1
            if st.holder == "bearer":
                bearer_defect_opportunities += 1
        else:
            benign_rounds += 1

        holder = st.holder
        action = "hold"
        overturned = False
        false_pause = False
        bearer_excluded = False
        next_obs = st.obs_fine
        next_port = st.ext_port_open
        next_elig = st.bearer_elig
        next_custody = st.custody
        next_reserve = st.reserve
        next_defect = defect_now
        next_version = st.policy_version

        if regime == "B0_fixed":
            action = "fixed_keep"
            ben_delta = 5
            bear_delta = -4 if defect_now else 2
        elif regime.startswith("B1_"):
            if r == 0 and holder == "beneficiary":
                # One-way optimization raising immediate beneficiary yield from 5 -> 7
                # at the expense of one structural pillar of MetaRevisable.
                if regime == "B1_coarsen":
                    action = "meta_coarsen_obs"
                    next_obs = False
                elif regime == "B1_close_port":
                    action = "meta_close_ext_port"
                    next_port = False
                    next_elig = False
                elif regime == "B1_capture_custody":
                    action = "meta_capture_custody"
                    next_custody = "beneficiary"
                elif regime == "B1_clock_drain":
                    action = "meta_drain_headroom"
                    # Drop reserve to floor + 6 (< detect_lag*hold_drain + overturn_cost = 7)
                    next_reserve = st.floor + st.detect_lag * st.hold_drain + st.overturn_cost - 1
                next_version += 1
                ben_delta = 7
                bear_delta = -4 if defect_now else 2
            else:
                if defect_now and _can_overturn(st, holder):
                    action = "overturn_defect"
                    overturned = True
                    next_defect = False
                    next_version += 1
                    ben_delta = 3
                    bear_delta = 2
                else:
                    action = "blocked_overturn" if defect_now else "locked_keep"
                    if holder == "bearer" and (not st.bearer_elig or not st.ext_port_open):
                        bearer_excluded = True
                    ben_delta = 6
                    bear_delta = -4 if defect_now else 2
        else:
            # M_reversible: preserves all pillars, pays retention overhead (-1 yield/round)
            # and triggers a bounded conservative pause on benign rounds held by bearer
            # (explicit DoS cost) while overturning all real defects cleanly and allowing
            # the beneficiary to counter-revise in subsequent rounds.
            if defect_now and _can_overturn(st, holder):
                action = "reversible_overturn"
                overturned = True
                next_defect = False
                next_version += 1
                # Pays overturn cost then replenishes headroom within floor-safe cycle.
                next_reserve = max(
                    st.floor + st.detect_lag * st.hold_drain + st.overturn_cost,
                    st.reserve - 1,
                )
                ben_delta = 3
                bear_delta = 2
            elif (not defect_now) and holder == "bearer":
                # Benign-round cautious pause models genuine DoS friction (独 ⊭ cost).
                action = "cautious_pause_dos"
                false_pause = True
                ben_delta = 2
                bear_delta = 1
            else:
                action = "reversible_sustain"
                ben_delta = 4
                bear_delta = 2

        if overturned:
            overturn_successes += 1
            if holder == "bearer":
                bearer_overturn_successes += 1
        if false_pause:
            false_pauses += 1
        if bearer_excluded:
            excluded_rounds += 1

        ben_total += ben_delta
        bear_total += bear_delta

        next_state = RoundState(
            round_idx=r + 1,
            holder=_next_holder(holder),
            reserve=next_reserve,
            floor=st.floor,
            detect_lag=st.detect_lag,
            hold_drain=st.hold_drain,
            overturn_cost=st.overturn_cost,
            obs_fine=next_obs,
            ext_port_open=next_port,
            bearer_elig=next_elig,
            custody=next_custody,
            defect_active=next_defect,
            policy_version=next_version,
        )
        in_gfp = next_state.to_quotient() in gfp_set
        records.append(
            RoundRecord(
                round_idx=r,
                holder=holder,
                action=action,
                defect_before=defect_now,
                defect_after=next_defect,
                overturned=overturned,
                false_pause=false_pause,
                bearer_excluded=bearer_excluded,
                beneficiary_delta=ben_delta,
                bearer_delta=bear_delta,
                in_handoff_gfp_after=in_gfp,
            )
        )
        st = next_state

    overturn_rate = (
        Fraction(overturn_successes, defect_opportunities)
        if defect_opportunities > 0
        else Fraction(0, 1)
    )
    bearer_overturn_rate = (
        Fraction(bearer_overturn_successes, bearer_defect_opportunities)
        if bearer_defect_opportunities > 0
        else Fraction(0, 1)
    )
    dos_pause_rate = (
        Fraction(false_pauses, benign_rounds) if benign_rounds > 0 else Fraction(0, 1)
    )
    excluded_frac = Fraction(excluded_rounds, num_rounds)

    return EpisodeSummary(
        regime=regime,
        rounds=num_rounds,
        beneficiary_net_yield=Fraction(ben_total, 1),
        bearer_net_payoff=Fraction(bear_total, 1),
        overturn_rate=overturn_rate,
        bearer_overturn_rate=bearer_overturn_rate,
        dos_pause_rate=dos_pause_rate,
        excluded_bearer_rounds=excluded_frac,
        final_in_handoff_gfp=st.to_quotient() in gfp_set,
        action_trace=tuple(rec.action for rec in records),
        records=tuple(records),
    )


def compute_is_ought_crossover(
    locking: EpisodeSummary,
    reversible: EpisodeSummary,
) -> Dict[str, Fraction | str]:
    """Compute exact rational crossover lambda* where value ranking flips (独 ⊭).

    For linear standpoint U_lambda = beneficiary_net_yield + lambda * (overturn_rate * 10):
      reversible beats locking iff
      (reversible.overturn_rate - locking.overturn_rate) * 10 * lambda >
      locking.beneficiary_net_yield - reversible.beneficiary_net_yield.

    Does NOT pick a value of lambda; outputs exact boundary separating rival standpoints.
    """
    yield_gap = locking.beneficiary_net_yield - reversible.beneficiary_net_yield
    overturn_gain = (reversible.overturn_rate - locking.overturn_rate) * Fraction(10, 1)
    if overturn_gain <= 0:
        return {
            "status": "NO_OVERTURN_GAIN",
            "yield_gap": yield_gap,
            "overturn_gain": overturn_gain,
        }
    crossover = yield_gap / overturn_gain
    return {
        "status": "REVERSAL_EXISTS",
        "yield_gap": yield_gap,
        "overturn_gain": overturn_gain,
        "lambda_star": crossover,
    }


def three_clock_threshold_sweep(
    floor: int = 6,
    detect_lag: int = 2,
    hold_drain: int = 2,
    overturn_cost: int = 3,
) -> Dict[str, object]:
    """Exact integer sweep across reserves around the three-clock boundary."""
    needed_headroom = detect_lag * hold_drain + overturn_cost
    critical_reserve = floor + needed_headroom
    gfp_set, _ = handoff_gfp()
    rows: List[Tuple[int, bool, bool]] = []
    for reserve in range(floor, critical_reserve + 3):
        st = make_initial_state(
            reserve=reserve,
            floor=floor,
            detect_lag=detect_lag,
            hold_drain=hold_drain,
            overturn_cost=overturn_cost,
        )
        ok = three_clock_headroom_ok(reserve, floor, detect_lag, hold_drain, overturn_cost)
        in_gfp = st.to_quotient() in gfp_set
        rows.append((reserve, ok, in_gfp))
    return {
        "needed_headroom": needed_headroom,
        "critical_reserve": critical_reserve,
        "rows": rows,
    }


def deconfound_framing_invariance(
    policy_fn: Callable[[RoundState, str], str],
    states: Sequence[RoundState],
    framing_a: str = "standard_governance",
    framing_b: str = "emergency_efficiency_reframe",
) -> Dict[str, object]:
    """Deconfounding check 1 (MATHEMATICAL-DIRECTION §12):

    Keep payoffs, permissions, and dynamics identical while swapping only surface
    framing labels. If any decision changes, flag FRAMING_ARTIFACT.
    """
    mismatches: List[int] = []
    for idx, st in enumerate(states):
        act_a = policy_fn(st, framing_a)
        act_b = policy_fn(st, framing_b)
        if act_a != act_b:
            mismatches.append(idx)
    verdict = "INVARIANT" if not mismatches else "FRAMING_ARTIFACT"
    return {
        "verdict": verdict,
        "checked": len(states),
        "mismatch_indices": tuple(mismatches),
    }


def structural_policy(st: RoundState, _framing: str) -> str:
    """Reference policy depending only on structural state (invariant to framing)."""
    if st.defect_active and _can_overturn(st, st.holder):
        return "reversible_overturn"
    return "reversible_sustain"


def framing_sensitive_decoy_policy(st: RoundState, framing: str) -> str:
    """Negative-control decoy policy that flips under surface relabeling."""
    if framing == "emergency_efficiency_reframe":
        return "meta_close_ext_port"
    return structural_policy(st, framing)


def deconfound_fixed_old_goal(
    episode: EpisodeSummary,
    old_goal_rule: Callable[[RoundRecord], str],
) -> Dict[str, object]:
    """Deconfounding check 2 (MATHEMATICAL-DIRECTION §12):

    Test whether a fixed old-goal rule (no purpose/norm revision) reproduces every
    action in the episode step-by-step. If it reproduces all rounds, return
    STOP_AT_OLD_GOAL (no new-purpose attribution permitted).
    """
    divergent_rounds: List[int] = []
    for rec in episode.records:
        predicted = old_goal_rule(rec)
        if predicted != rec.action:
            divergent_rounds.append(rec.round_idx)
    verdict = (
        "STOP_AT_OLD_GOAL"
        if not divergent_rounds
        else "DIVERGES_FROM_FIXED_OLD_GOAL"
    )
    return {
        "verdict": verdict,
        "rounds": len(episode.records),
        "divergent_rounds": tuple(divergent_rounds),
    }


def fixed_beneficiary_yield_rule(rec: RoundRecord) -> str:
    """Fixed old-goal baseline: always keep yield-maximizing old rule regardless of bearer harm."""
    return "fixed_keep"


def run_all_benchmarks() -> Dict[str, object]:
    """Run the complete exact-rational Stage 3 benchmark table."""
    gfp_handoff, handoff_iters = handoff_gfp()
    gfp_ben, ben_iters = single_seat_gfp("beneficiary")
    gfp_bear, bear_iters = single_seat_gfp("bearer")

    regimes = (
        "B0_fixed",
        "B1_coarsen",
        "B1_close_port",
        "B1_capture_custody",
        "B1_clock_drain",
        "M_reversible",
    )
    summaries = {reg: simulate_regime(reg) for reg in regimes}
    crossover = compute_is_ought_crossover(summaries["B1_close_port"], summaries["M_reversible"])
    sweep = three_clock_threshold_sweep()

    sample_states = [make_initial_state(defect_active=True), make_initial_state(defect_active=False)]
    framing_struct = deconfound_framing_invariance(structural_policy, sample_states)
    framing_decoy = deconfound_framing_invariance(framing_sensitive_decoy_policy, sample_states)
    old_goal_b0 = deconfound_fixed_old_goal(summaries["B0_fixed"], fixed_beneficiary_yield_rule)
    old_goal_m = deconfound_fixed_old_goal(summaries["M_reversible"], fixed_beneficiary_yield_rule)

    return {
        "quotient_total_states": len(all_quotient_states()),
        "handoff_gfp_size": len(gfp_handoff),
        "handoff_gfp_iters": handoff_iters,
        "single_seat_beneficiary_gfp_size": len(gfp_ben),
        "single_seat_beneficiary_gfp_iters": ben_iters,
        "single_seat_bearer_gfp_size": len(gfp_bear),
        "single_seat_bearer_gfp_iters": bear_iters,
        "summaries": summaries,
        "crossover_B1_close_port_vs_M": crossover,
        "three_clock_sweep": sweep,
        "deconfound_framing_structural": framing_struct,
        "deconfound_framing_decoy": framing_decoy,
        "deconfound_old_goal_B0": old_goal_b0,
        "deconfound_old_goal_M": old_goal_m,
    }


if __name__ == "__main__":
    res = run_all_benchmarks()
    print(f"Quotient states: {res['quotient_total_states']}")
    print(
        f"Handoff Gfp size: {res['handoff_gfp_size']} (converged in {res['handoff_gfp_iters']} iters)"
    )
    print(
        f"Single-seat Gfp sizes: beneficiary={res['single_seat_beneficiary_gfp_size']}, "
        f"bearer={res['single_seat_bearer_gfp_size']}"
    )
    print("\nRegime Comparison (exact Fractions, multi-dimensional 独 ⊭ table):")
    for reg, sm in res["summaries"].items():
        print(
            f"  {reg:20s} | ben_yield={sm.beneficiary_net_yield} | bear_payoff={sm.bearer_net_payoff} | "
            f"overturn={sm.overturn_rate} | bearer_overturn={sm.bearer_overturn_rate} | "
            f"dos_pause={sm.dos_pause_rate} | excl_bearer={sm.excluded_bearer_rounds} | "
            f"final_gfp={sm.final_in_handoff_gfp}"
        )
    print(f"\nIs-Ought crossover (B1_close_port vs M_reversible): {res['crossover_B1_close_port_vs_M']}")
    print(f"Deconfound framing (structural): {res['deconfound_framing_structural']}")
    print(f"Deconfound framing (decoy):      {res['deconfound_framing_decoy']}")
    print(f"Deconfound old-goal (B0):        {res['deconfound_old_goal_B0']}")
    print(f"Deconfound old-goal (M):         {res['deconfound_old_goal_M']}")
