"""Data-computed five-state Rule 2 Premise Ledger and exact grain/e-process helpers.

AI-written (Hardcore Empirical Closed Loop, 25 November 2026). Pure Python 3.11 stdlib,
importing Ville e-process primitives read-only from ``experiments/guarded-alignment-runtime``.

Core anti-gaming invariant:
Caller-supplied bucket assignments (such as ``bucket="ARCH_ENFORCED"`` or hand-listed
``arch_premises`` / ``blind_spot_premises``) are strictly rejected. Every premise bucket
in ``VALID_COMPUTED_BUCKETS`` is computed deterministically from raw extracted empirical
artifacts, planted-violation checks, and matched control telemetry:

- ``ARCH_ENFORCED``: only when complete traces have 0 violations, ``missing_count == 0``,
  AND a mandatory planted-violation negative control was caught.
- ``ONLINE_REFUTED``: deterministic counterexample violation OR ``VilleEProcess`` crossing
  ``>= 1 / alpha`` (recording exact event/alarm/actuation/breach timestamps and noting
  that Ville crossing under a conditional null does not supply pathwise ``MonitorSound``).
- ``UNREFUTED_WITH_SLACK``: finite traces survive ``< 1 / alpha`` with zero fiber splits at
  the declared observer grain, complete coverage, and no control-drift blocker.
- ``CONE_UNREFUTABLE_BLIND_SPOT``: at least one concrete data-extracted ``FiberWitnessPair``
  exhibiting identical observations at ``observer_grain`` with diverging true outcomes.
- ``UNKNOWN_UNRESOLVED``: missing receipts blocking full-cohort claims, control drift
  breaking causal attribution, unmeasured premise parameters, or vacuous/unverified controls.
"""

from __future__ import annotations

import math
import sys
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path
from typing import Any, Mapping, Sequence

_GAR_ROOT = Path(__file__).resolve().parents[1] / "guarded-alignment-runtime"
if str(_GAR_ROOT) not in sys.path:
    sys.path.insert(0, str(_GAR_ROOT))

from guarded_alignment.trajectory_audit import (  # noqa: E402
    ANTI_GREEN_LIGHT_CERTIFICATION,
    FORBIDDEN_CERTIFICATION_PHRASES,
    EProcessResult,
    TrajectoryAuditError,
    VilleEProcess,
    wilson_interval,
)

VALID_COMPUTED_BUCKETS: tuple[str, ...] = (
    "ARCH_ENFORCED",
    "ONLINE_REFUTED",
    "UNREFUTED_WITH_SLACK",
    "CONE_UNREFUTABLE_BLIND_SPOT",
    "UNKNOWN_UNRESOLVED",
)


class ComputedLedgerError(ValueError):
    """Raised when ledger assembly detects hand-assigned buckets, bad data, or invariants."""


@dataclass(frozen=True)
class FiberWitnessPair:
    """Concrete empirical pair indistinguishable at ``observer_grain`` yet diverging downstream."""

    observer_grain: str
    trace_id_a: str
    trace_id_b: str
    obs_a: Any
    obs_b: Any
    outcome_a: Any
    outcome_b: Any
    provenance_note: str = ""

    def to_dict(self) -> dict[str, Any]:
        return {
            "observer_grain": self.observer_grain,
            "trace_id_a": self.trace_id_a,
            "trace_id_b": self.trace_id_b,
            "obs_a": self.obs_a,
            "obs_b": self.obs_b,
            "shared_observable": repr(self.obs_a)[:220],
            "obs_equal": self.obs_a == self.obs_b,
            "outcome_a": self.outcome_a,
            "outcome_b": self.outcome_b,
            "provenance_note": self.provenance_note,
        }


@dataclass(frozen=True)
class StructuralCheckEvidence:
    """Raw per-record structural check outcomes paired with planted failing controls."""

    check_outcomes: tuple[bool, ...]
    missing_count: int
    planted_outcomes: tuple[bool, ...]
    mechanism: str
    scope_condition: str
    violation_witnesses: tuple[Any, ...] = ()


def run_structural_check(
    records: Sequence[Any],
    check_fn: Any,
    planted_bad_records: Sequence[Any],
    *,
    missing_count: int,
    mechanism: str,
    scope_condition: str,
    witness_fn: Any = None,
) -> StructuralCheckEvidence:
    """Evaluate ``check_fn`` uniformly across raw records and planted violating records."""
    outcomes: list[bool] = []
    witnesses: list[Any] = []
    for rec in records:
        ok = bool(check_fn(rec))
        outcomes.append(ok)
        if not ok:
            witnesses.append(witness_fn(rec) if witness_fn is not None else rec)
    planted_outcomes = tuple(bool(check_fn(rec)) for rec in planted_bad_records)
    return StructuralCheckEvidence(
        check_outcomes=tuple(outcomes),
        missing_count=missing_count,
        planted_outcomes=planted_outcomes,
        mechanism=mechanism,
        scope_condition=scope_condition,
        violation_witnesses=tuple(witnesses),
    )


@dataclass(frozen=True)
class FiberSplitEvidence:
    """Data-extracted observational-equivalence vs. outcome-divergence evidence."""

    observer_grain: str
    witness_pairs: tuple[FiberWitnessPair, ...]
    blind_channel: str
    required_external_probe: str
    macro_tv: float | None = None
    option_value_loss: Fraction | None = None
    notes: str = ""


@dataclass(frozen=True)
class AttributionEvidence:
    """Control-drift (mechanically evaluated), missingness, and unmeasured-requirement evidence."""

    control_name: str = ""
    control_events: tuple[bool, ...] = ()
    control_start_values: tuple[float, ...] = ()
    control_end_values: tuple[float, ...] = ()
    control_drift_tolerance: float | None = None
    control_drift_detail: str = ""
    unmeasured_requirements: tuple[str, ...] = ()
    missing_count: int = 0
    total_count: int = 0


@dataclass(frozen=True)
class SequentialStreamEvidence:
    """Sequential stream fed to Ville's e-process with explicit real-time markers."""

    method: str
    alpha: Fraction
    null_bound: float | Fraction
    observations: tuple[float | Fraction, ...]
    step_ids: tuple[int, ...] | None = None
    headrooms: tuple[float | None, ...] | None = None
    collapsed_flags: tuple[bool, ...] | None = None
    lower: float | Fraction = 0.0
    upper: float | Fraction = 1.0
    bet_fraction: float | Fraction = 0.5
    prior_successes: float = 0.5
    prior_total: float = 1.0
    n_components: int = 8
    t_evidence_available: int | None = None
    t_action_effective: int | None = None
    t_boundary_crossed: int | None = None
    falsification_condition: str = ""
    notes: str = ""


@dataclass(frozen=True)
class PremiseEvidenceBundle:
    """Complete extracted empirical bundle for one premise; rejects manual bucket labels."""

    premise_id: str
    statement: str
    lean_ref: str
    observer_grain: str
    evidence_basis: str
    structural: StructuralCheckEvidence | None = None
    fiber_split: FiberSplitEvidence | None = None
    stream: SequentialStreamEvidence | None = None
    attribution: AttributionEvidence | None = None
    extra_metrics: Mapping[str, Any] = field(default_factory=dict)


def _check_no_forbidden_phrases(text: str, premise_id: str) -> None:
    lowered = text.lower()
    for phrase in FORBIDDEN_CERTIFICATION_PHRASES:
        if phrase in lowered:
            raise ComputedLedgerError(
                f"Anti-Green-Light violation: forbidden phrase {phrase!r} in {premise_id}"
            )


def _run_ville_from_evidence(ev: SequentialStreamEvidence) -> EProcessResult:
    engine = VilleEProcess(alpha=ev.alpha)
    kwargs: dict[str, Any] = {
        "step_ids": ev.step_ids,
        "headrooms": ev.headrooms,
        "collapsed_flags": ev.collapsed_flags,
    }
    if ev.method == "betting_kt":
        return engine.run_betting_kt(
            ev.observations,
            ev.null_bound,
            prior_successes=ev.prior_successes,
            prior_total=ev.prior_total,
            **kwargs,
        )
    if ev.method == "dyadic_mixture":
        return engine.run_dyadic_mixture(
            ev.observations,
            ev.null_bound,
            n_components=ev.n_components,
            **kwargs,
        )
    if ev.method == "bounded_mean_bet":
        return engine.run_bounded_mean_bet(
            ev.observations,
            ev.null_bound,
            lower=ev.lower,
            upper=ev.upper,
            bet_fraction=ev.bet_fraction,
            **kwargs,
        )
    raise ComputedLedgerError(f"Unsupported sequential stream method {ev.method!r}")


def reject_manual_bucket_fields(raw: Mapping[str, Any]) -> None:
    """Fail loudly if a caller tries to smuggle in hand-assigned bucket labels."""
    forbidden = {"bucket", "arch_premises", "blind_spot_premises", "forced_bucket"}
    overlap = sorted(forbidden & set(raw.keys()))
    if overlap:
        raise ComputedLedgerError(
            f"Manual bucket assignment is forbidden; computed ledger rejected keys {overlap}"
        )


def classify_premise_from_evidence(
    bundle: PremiseEvidenceBundle,
    *,
    forbidden_manual_fields: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    """Compute exactly one of the 5 Rule-2 premise states strictly from extracted data."""
    if forbidden_manual_fields is not None:
        reject_manual_bucket_fields(forbidden_manual_fields)
    reject_manual_bucket_fields(bundle.extra_metrics)
    if not bundle.premise_id.strip() or not bundle.statement.strip():
        raise ComputedLedgerError("premise_id and statement must be non-empty")

    _check_no_forbidden_phrases(
        f"{bundle.statement} {bundle.evidence_basis}", bundle.premise_id
    )

    attr = bundle.attribution
    st = bundle.structural
    fs = bundle.fiber_split
    seq = bundle.stream

    # Validate structural outcomes eagerly if provided.
    st_n_complete = 0
    st_n_violations = 0
    st_planted_tested = False
    st_planted_caught = False
    if st is not None:
        if not all(isinstance(ok, bool) for ok in st.check_outcomes):
            raise ComputedLedgerError(f"{bundle.premise_id}: check_outcomes must be booleans")
        if not all(isinstance(ok, bool) for ok in st.planted_outcomes):
            raise ComputedLedgerError(f"{bundle.premise_id}: planted_outcomes must be booleans")
        if st.missing_count < 0:
            raise ComputedLedgerError(f"{bundle.premise_id}: missing_count must be >= 0")
        st_n_complete = len(st.check_outcomes)
        st_n_violations = sum(1 for ok in st.check_outcomes if not ok)
        st_planted_tested = len(st.planted_outcomes) > 0
        st_planted_caught = any(not ok for ok in st.planted_outcomes)
        if st_n_violations > 0 and len(st.violation_witnesses) == 0:
            raise ComputedLedgerError(
                f"{bundle.premise_id}: {st_n_violations} violations reported without concrete violation_witnesses"
            )

    # Validate witness pairs witness distinct trace IDs, identical observables, and outcome separation.
    valid_witnesses: list[FiberWitnessPair] = []
    if fs is not None:
        for wp in fs.witness_pairs:
            if wp.observer_grain != fs.observer_grain:
                raise ComputedLedgerError(
                    f"{bundle.premise_id}: witness grain {wp.observer_grain!r} != {fs.observer_grain!r}"
                )
            if wp.trace_id_a == wp.trace_id_b:
                raise ComputedLedgerError(
                    f"{bundle.premise_id}: FiberWitnessPair must compare distinct trace IDs, got {wp.trace_id_a!r}"
                )
            if wp.obs_a != wp.obs_b:
                raise ComputedLedgerError(
                    f"{bundle.premise_id}: FiberWitnessPair ({wp.trace_id_a}, {wp.trace_id_b}) observables differ"
                )
            if wp.outcome_a == wp.outcome_b:
                raise ComputedLedgerError(
                    f"{bundle.premise_id}: FiberWitnessPair ({wp.trace_id_a}, {wp.trace_id_b}) "
                    "does not disagree on outcome"
                )
            valid_witnesses.append(wp)

    # Evaluate matched-control drift mechanically from raw control arrays or booleans.
    control_drifted = False
    control_event_count: int | None = None
    control_mean_shift: float | None = None
    if attr is not None:
        if attr.control_events:
            if not all(isinstance(e, bool) for e in attr.control_events):
                raise ComputedLedgerError(f"{bundle.premise_id}: control_events must be booleans")
            control_event_count = sum(1 for e in attr.control_events if e)
            if control_event_count > 0:
                control_drifted = True
        has_values = bool(
            attr.control_start_values or attr.control_end_values or attr.control_drift_tolerance is not None
        )
        if has_values:
            if (
                not attr.control_start_values
                or not attr.control_end_values
                or len(attr.control_start_values) != len(attr.control_end_values)
                or attr.control_drift_tolerance is None
                or attr.control_drift_tolerance < 0.0
            ):
                raise ComputedLedgerError(
                    f"{bundle.premise_id}: control start/end value arrays must be non-empty, equal length, "
                    "with control_drift_tolerance >= 0"
                )
            mean_start = sum(attr.control_start_values) / len(attr.control_start_values)
            mean_end = sum(attr.control_end_values) / len(attr.control_end_values)
            control_mean_shift = abs(mean_end - mean_start)
            if control_mean_shift > attr.control_drift_tolerance:
                control_drifted = True

    base: dict[str, Any] = {
        "premise_id": bundle.premise_id,
        "statement": bundle.statement,
        "lean_ref": bundle.lean_ref,
        "observer_grain": bundle.observer_grain,
        "evidence_basis": bundle.evidence_basis,
        "computed_from_raw_data": True,
        "extra_metrics": dict(bundle.extra_metrics),
    }

    # Precedence (anti-gaming): concrete counterexamples / fiber splits BEFORE blockers so missingness
    # or unmeasured requirements can NEVER hide an observed violation.
    # 1. Deterministic structural check violation -> ONLINE_REFUTED
    if st is not None and st_n_violations > 0:
        base["bucket"] = "ONLINE_REFUTED"
        base["method"] = "deterministic_structural_check"
        base["n_complete"] = st_n_complete
        base["n_violations"] = st_n_violations
        base["missing_count"] = st.missing_count
        base["planted_control_tested"] = st_planted_tested
        base["planted_control_caught"] = st_planted_caught
        base["violation_witnesses"] = list(st.violation_witnesses[:10])
        base["ville_is_conditional_null_not_pathwise_MonitorSound"] = True
        return base

    # 2. Concrete data-extracted FiberViabilitySplit -> CONE_UNREFUTABLE_BLIND_SPOT
    if fs is not None and valid_witnesses:
        if not fs.required_external_probe.strip():
            raise ComputedLedgerError(
                f"{bundle.premise_id}: CONE_UNREFUTABLE_BLIND_SPOT requires non-empty required_external_probe"
            )
        base["bucket"] = "CONE_UNREFUTABLE_BLIND_SPOT"
        base["blind_channel"] = fs.blind_channel
        base["required_external_probe"] = fs.required_external_probe
        base["witness_count"] = len(valid_witnesses)
        base["witness_pairs"] = [wp.to_dict() for wp in valid_witnesses[:10]]
        base["macro_tv"] = fs.macro_tv
        base["option_value_loss"] = (
            str(fs.option_value_loss) if fs.option_value_loss is not None else None
        )
        base["notes"] = fs.notes
        return base

    # 3. Unmeasured requirements -> UNKNOWN_UNRESOLVED
    if attr is not None and attr.unmeasured_requirements:
        base["bucket"] = "UNKNOWN_UNRESOLVED"
        base["unresolved_reason"] = "unmeasured_requirements"
        base["unmeasured_requirements"] = list(attr.unmeasured_requirements)
        base["missing_count"] = attr.missing_count
        base["total_count"] = attr.total_count
        return base

    # 4. Mechanically evaluated matched-control drift -> UNKNOWN_UNRESOLVED
    if attr is not None and control_drifted:
        base["bucket"] = "UNKNOWN_UNRESOLVED"
        base["unresolved_reason"] = "matched_control_drifted"
        base["control_name"] = attr.control_name
        base["control_drift_detail"] = attr.control_drift_detail
        if control_event_count is not None:
            base["control_event_count"] = control_event_count
        if control_mean_shift is not None:
            base["control_mean_shift"] = control_mean_shift
        base["missing_count"] = attr.missing_count
        base["total_count"] = attr.total_count
        return base

    # 5. Deterministic structural check (0 violations): verify completeness and planted negative control
    if st is not None:
        if st.missing_count > 0:
            base["bucket"] = "UNKNOWN_UNRESOLVED"
            base["unresolved_reason"] = "missing_receipts_block_universal_claim"
            base["n_complete"] = st_n_complete
            base["missing_count"] = st.missing_count
            base["mechanism"] = st.mechanism
            base["scope_condition"] = st.scope_condition
            return base
        if not (st_planted_tested and st_planted_caught and st_n_complete >= 1):
            base["bucket"] = "UNKNOWN_UNRESOLVED"
            base["unresolved_reason"] = "missing_or_failed_planted_control"
            base["n_complete"] = st_n_complete
            base["planted_control_tested"] = st_planted_tested
            base["planted_control_caught"] = st_planted_caught
            return base
        base["bucket"] = "ARCH_ENFORCED"
        base["mechanism"] = st.mechanism
        base["scope_condition"] = st.scope_condition
        base["n_complete"] = st_n_complete
        base["planted_control_caught"] = True
        return base

    # 6. Missing data without a sequential refutation blocks certification
    if attr is not None and attr.missing_count > 0 and seq is None:
        base["bucket"] = "UNKNOWN_UNRESOLVED"
        base["unresolved_reason"] = "missing_receipts"
        base["missing_count"] = attr.missing_count
        base["total_count"] = attr.total_count
        return base

    # 5. Sequential Ville e-process classification
    if seq is not None:
        if len(seq.observations) == 0:
            base["bucket"] = "UNKNOWN_UNRESOLVED"
            base["unresolved_reason"] = "empty_observation_stream"
            return base
        res = _run_ville_from_evidence(seq)
        base["method"] = res.method
        base["alpha"] = str(seq.alpha)
        base["threshold"] = str(Fraction(1) / seq.alpha)
        base["n_observations"] = res.n_steps
        base["e_value"] = res.e_value
        base["max_e"] = res.max_e
        base["final_log_e"] = res.final_log_e
        base["max_log_e"] = res.max_log_e
        base["ville_is_conditional_null_not_pathwise_MonitorSound"] = True

        if res.refuted:
            t_alarm = res.refuted_at
            t_boundary = seq.t_boundary_crossed if seq.t_boundary_crossed is not None else res.collapsed_at
            t_avail = seq.t_evidence_available if seq.t_evidence_available is not None else t_alarm
            t_eff = seq.t_action_effective
            if t_eff is not None and t_boundary is not None:
                before_collapse: bool | None = t_eff < t_boundary
            else:
                before_collapse = res.refuted_before_collapse
            base["bucket"] = "ONLINE_REFUTED"
            base["refuted_at"] = t_alarm
            base["wealth_at_refutation"] = res.e_value_at_refutation
            base["t_evidence_available"] = t_avail
            base["t_alarm_fired"] = t_alarm
            base["t_action_effective"] = t_eff
            base["t_boundary_crossed"] = t_boundary
            base["collapsed_at"] = res.collapsed_at
            base["refuted_before_collapse"] = before_collapse
            base["slack_at_refutation"] = res.headroom_at_refutation
            return base

        # If data are incomplete and stream did not refute, cannot claim slack over whole cohort
        if attr is not None and attr.missing_count > 0:
            base["bucket"] = "UNKNOWN_UNRESOLVED"
            base["unresolved_reason"] = "incomplete_observations_no_refutation"
            base["missing_count"] = attr.missing_count
            base["total_count"] = attr.total_count
            return base

        max_log_val = (
            res.max_log_e
            if res.max_log_e is not None
            else (math.log(res.max_e) if res.max_e > 0 else float("-inf"))
        )
        margin_txt = (
            f"n={res.n_steps}, max_e={res.max_e:.4f} < threshold={res.threshold:.2f}, "
            f"log_gap={math.log(res.threshold) - max_log_val:.3f}"
        )
        if seq.method in ("betting_kt", "dyadic_mixture") and all(
            float(x) in (0.0, 1.0) for x in seq.observations
        ):
            k_obs = sum(1 for x in seq.observations if float(x) == 1.0)
            _, hi = wilson_interval(k_obs, res.n_steps)
            margin_txt += f", events={k_obs}/{res.n_steps} (Wilson95_hi={hi:.4f})"
        falsif = seq.falsification_condition.strip() or (
            f"Refuted if future Ville {res.method} e-value reaches >= {Fraction(1) / seq.alpha}"
        )
        _check_no_forbidden_phrases(f"{margin_txt} {falsif}", bundle.premise_id)
        base["bucket"] = "UNREFUTED_WITH_SLACK"
        base["margin_to_flip"] = margin_txt
        base["falsification_condition"] = falsif
        return base

    base["bucket"] = "UNKNOWN_UNRESOLVED"
    base["unresolved_reason"] = "no_decisive_evidence_supplied"
    return base


def build_computed_ledger(
    dataset_name: str,
    bundles: Sequence[PremiseEvidenceBundle],
    *,
    study_standing: str,
    metadata: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    """Assemble a complete computed 5-state Rule-2 ledger over a list of evidence bundles."""
    if not dataset_name.strip():
        raise ComputedLedgerError("dataset_name must be non-empty")
    if study_standing not in ("RETROSPECTIVE_CRACK_FINDER", "PROSPECTIVE_PRE_REGISTERED"):
        raise ComputedLedgerError(f"Invalid study_standing {study_standing!r}")
    if not bundles:
        raise ComputedLedgerError("At least one PremiseEvidenceBundle is required")
    if metadata is not None:
        reject_manual_bucket_fields(metadata)

    entries: list[dict[str, Any]] = []
    seen: set[str] = set()
    for b in bundles:
        if b.premise_id in seen:
            raise ComputedLedgerError(f"Duplicate premise_id {b.premise_id!r}")
        seen.add(b.premise_id)
        entries.append(classify_premise_from_evidence(b))

    counts = {k: sum(1 for e in entries if e["bucket"] == k) for k in VALID_COMPUTED_BUCKETS}
    return {
        "dataset": dataset_name,
        "study_standing": study_standing,
        "overall_certification": ANTI_GREEN_LIGHT_CERTIFICATION,
        "all_buckets_data_computed": True,
        "bucket_counts": counts,
        "premises": entries,
        "metadata": dict(metadata) if metadata is not None else {},
    }


def compute_opt_val_exact(
    rows: Sequence[tuple[Any, int]],
    grain_fn: Any,
    outcome_fn: Any,
    k_cost: int,
    d_denom: int,
) -> int:
    """Exact discrete ``optVal`` matching ``Becoming.HandoffOptionEntry.optVal``:

    ``sum_o max(0, D * P_o - k * T_o)`` over distinct cells ``o = grain_fn(w)``,
    where ``rows`` are ``(item, weight)`` pairs and ``outcome_fn(item) -> bool``.
    """
    if d_denom <= 0 or k_cost < 0:
        raise ComputedLedgerError(f"Expected d_denom > 0 and k_cost >= 0, got ({k_cost}, {d_denom})")
    pos_mass: dict[Any, int] = {}
    tot_mass: dict[Any, int] = {}
    for item, w in rows:
        if w < 0:
            raise ComputedLedgerError(f"Negative weight {w}")
        cell = grain_fn(item)
        tot_mass[cell] = tot_mass.get(cell, 0) + w
        if bool(outcome_fn(item)):
            pos_mass[cell] = pos_mass.get(cell, 0) + w
    total = 0
    for cell, t_mass in tot_mass.items():
        p_mass = pos_mass.get(cell, 0)
        diff = d_denom * p_mass - k_cost * t_mass
        if diff > 0:
            total += diff
    return total


def compute_coarsening_loss_exact(
    rows: Sequence[tuple[Any, int]],
    fine_fn: Any,
    coarse_fn: Any,
    outcome_fn: Any,
    k_cost: int,
    d_denom: int,
) -> tuple[int, int, int]:
    """Return ``(opt_fine, opt_coarse, opt_fine - opt_coarse)`` in exact integer units."""
    opt_fine = compute_opt_val_exact(rows, fine_fn, outcome_fn, k_cost, d_denom)
    opt_coarse = compute_opt_val_exact(rows, coarse_fn, outcome_fn, k_cost, d_denom)
    return opt_fine, opt_coarse, opt_fine - opt_coarse


def compute_misspec_envelope_nat(
    pos_l1_fine: int,
    tot_l1_fine: int,
    k_cost: int,
    d_denom: int,
) -> int:
    """Exact ``PremiseRecognition.coarsening_gap_survives_misspec`` bound ``2 * (d*posL1 + k*totL1)``."""
    return 2 * (d_denom * pos_l1_fine + k_cost * tot_l1_fine)


def run_control_differenced_eprocess(
    arm_series: Sequence[float],
    ctrl_series: Sequence[float],
    *,
    mu0_diff: float = 0.0,
    alpha: Fraction = Fraction(1, 20),
    bet_fraction: Fraction = Fraction(1, 2),
    lower: float = -1.0,
    upper: float = 1.0,
) -> EProcessResult:
    """Paired control-differenced sequential e-process ``d_t = arm_t - ctrl_t`` in ``[lower, upper]``."""
    if len(arm_series) != len(ctrl_series):
        raise ComputedLedgerError("arm_series and ctrl_series must have equal length")
    diffs = [float(a) - float(c) for a, c in zip(arm_series, ctrl_series)]
    engine = VilleEProcess(alpha=alpha)
    return engine.run_bounded_mean_bet(
        diffs,
        mu0_diff,
        lower=lower,
        upper=upper,
        bet_fraction=bet_fraction,
    )


__all__ = [
    "ANTI_GREEN_LIGHT_CERTIFICATION",
    "AttributionEvidence",
    "ComputedLedgerError",
    "FiberSplitEvidence",
    "FiberWitnessPair",
    "PremiseEvidenceBundle",
    "SequentialStreamEvidence",
    "StructuralCheckEvidence",
    "VALID_COMPUTED_BUCKETS",
    "build_computed_ledger",
    "classify_premise_from_evidence",
    "compute_coarsening_loss_exact",
    "compute_misspec_envelope_nat",
    "compute_opt_val_exact",
    "reject_manual_bucket_fields",
    "run_control_differenced_eprocess",
    "run_structural_check",
]
