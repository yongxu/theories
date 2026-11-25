"""Data-computed five-state Rule 2 Premise Ledger and exact grain/e-process helpers.

AI-written (Hardcore Empirical Closed Loop, 25 November 2026). Pure Python 3.11 stdlib,
importing Ville e-process primitives read-only from ``experiments/guarded-alignment-runtime``.

Core anti-gaming invariant & two-layer trust boundary:
- **Layer 1 (``computed_ledger.py``, in-process data-driven ledger):** Caller-supplied
  bucket assignments (such as ``bucket="ARCH_ENFORCED"`` or hand-listed
  ``arch_premises`` / ``blind_spot_premises``) are strictly rejected. Every premise bucket
  in ``VALID_COMPUTED_BUCKETS`` is computed deterministically from caller-supplied empirical
  records, non-builtin predicates over unique non-empty ``Mapping`` items paired with
  schema-compatible planted negative controls, denominator reconciliation, ``source_records``
  and declared ``observer_grain`` consistency checks, and mechanically evaluated matched
  control telemetry.
- **Layer 2 (``independent_checks.py``, zero-circularity out-of-band corpus audit):** An
  in-process Python library cannot authenticate whether a caller synthesized artificial dicts
  or passed a mislabeled ``grain_fn``. For saved bridge ledgers and prospective batches,
  ``independent_checks.py`` independently verifies canonical premise specs (mapping
  ``premise_id`` -> expected ``observer_grain``, ``statement``, ``lean_ref``, and
  ``ARCH_ENFORCED`` mechanism/scope), raw corpus receipt/denominator counts, canonical
  AgentDojo ``G0``/``G1``/``G2`` projections on witness pairs, LA2 ``ARCH_ENFORCED`` backing,
  full LA4 ``P1..P6`` frozen outcomes & raw C1 run means, and prospective 60-tick replays.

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

import json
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

_FORBIDDEN_BUILTIN_PREDICATES = (bool, int, float, str, bytes, dict, list, tuple, set, object, len)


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
    """Raw records + check callable evaluated live against planted failing records."""

    records: tuple[Any, ...]
    check_fn: Any
    planted_bad_records: tuple[Any, ...]
    missing_count: int
    mechanism: str
    scope_condition: str
    witness_fn: Any = None
    expected_total: int | None = None


def run_structural_check(
    records: Sequence[Any],
    check_fn: Any,
    planted_bad_records: Sequence[Any],
    *,
    missing_count: int,
    mechanism: str,
    scope_condition: str,
    witness_fn: Any = None,
    expected_total: int | None = None,
) -> StructuralCheckEvidence:
    """Bind raw records, check predicate, and planted failing records for live ledger evaluation."""
    if not callable(check_fn):
        raise ComputedLedgerError("run_structural_check requires a callable check_fn")
    return StructuralCheckEvidence(
        records=tuple(records),
        check_fn=check_fn,
        planted_bad_records=tuple(planted_bad_records),
        missing_count=missing_count,
        mechanism=mechanism,
        scope_condition=scope_condition,
        witness_fn=witness_fn,
        expected_total=expected_total,
    )


@dataclass(frozen=True)
class FiberSplitEvidence:
    """Data-extracted observational-equivalence vs. outcome-divergence evidence with live corpus lookup."""

    observer_grain: str
    witness_pairs: tuple[FiberWitnessPair, ...]
    blind_channel: str
    required_external_probe: str
    source_records: Mapping[str, Any]
    grain_fn: Any
    outcome_fn: Any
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
    if not bundle.premise_id.strip() or not bundle.statement.strip() or not bundle.observer_grain.strip():
        raise ComputedLedgerError("premise_id, statement, and observer_grain must be non-empty")

    _check_no_forbidden_phrases(
        f"{bundle.statement} {bundle.evidence_basis}", bundle.premise_id
    )

    attr = bundle.attribution
    st = bundle.structural
    fs = bundle.fiber_split
    seq = bundle.stream

    # Evaluate structural predicate live over structured domain records and planted failing records.
    st_n_complete = 0
    st_n_violations = 0
    st_planted_tested = False
    st_planted_caught = False
    st_violation_witnesses: list[Any] = []
    if st is not None:
        if not callable(st.check_fn) or st.check_fn in _FORBIDDEN_BUILTIN_PREDICATES:
            raise ComputedLedgerError(
                f"{bundle.premise_id}: check_fn must be a non-trivial callable domain predicate"
            )
        if st.missing_count < 0:
            raise ComputedLedgerError(f"{bundle.premise_id}: missing_count must be >= 0")
        seen_signatures: set[str] = set()
        for rec in st.records:
            if not isinstance(rec, Mapping) or len(rec) == 0:
                raise ComputedLedgerError(
                    f"{bundle.premise_id}: StructuralCheckEvidence records must be non-empty structured Mappings"
                )
            sig = json.dumps(dict(rec), sort_keys=True, default=repr)
            if sig in seen_signatures:
                raise ComputedLedgerError(
                    f"{bundle.premise_id}: duplicate StructuralCheckEvidence record detected"
                )
            seen_signatures.add(sig)
            st_n_complete += 1
            if not bool(st.check_fn(rec)):
                st_n_violations += 1
                st_violation_witnesses.append(st.witness_fn(rec) if st.witness_fn is not None else rec)
        for bad_rec in st.planted_bad_records:
            if not isinstance(bad_rec, Mapping) or len(bad_rec) == 0:
                raise ComputedLedgerError(
                    f"{bundle.premise_id}: StructuralCheckEvidence planted_bad_records must be non-empty structured Mappings"
                )
        if st.records and st.planted_bad_records:
            record_keys = set().union(*(rec.keys() for rec in st.records))
            for bad_rec in st.planted_bad_records:
                if not set(bad_rec.keys()).issubset(record_keys):
                    raise ComputedLedgerError(
                        f"{bundle.premise_id}: planted_bad_records schema keys {sorted(bad_rec.keys())} "
                        f"not subset of record keys {sorted(record_keys)}"
                    )
        planted_outcomes = [bool(st.check_fn(rec)) for rec in st.planted_bad_records]
        st_planted_tested = len(planted_outcomes) > 0
        st_planted_caught = any(not ok for ok in planted_outcomes)
        if st.expected_total is not None and (st_n_complete + st.missing_count) != st.expected_total:
            raise ComputedLedgerError(
                f"{bundle.premise_id}: structural denominator mismatch "
                f"({st_n_complete} + {st.missing_count} != expected_total={st.expected_total})"
            )

    # Validate witness pairs against premise grain, live corpus source_records, grain_fn, and outcome_fn.
    valid_witnesses: list[FiberWitnessPair] = []
    if fs is not None:
        if fs.observer_grain != bundle.observer_grain:
            raise ComputedLedgerError(
                f"{bundle.premise_id}: FiberSplitEvidence grain {fs.observer_grain!r} "
                f"!= premise observer_grain {bundle.observer_grain!r}"
            )
        if not callable(fs.grain_fn) or not callable(fs.outcome_fn):
            raise ComputedLedgerError(
                f"{bundle.premise_id}: FiberSplitEvidence requires callable grain_fn and outcome_fn"
            )
        for wp in fs.witness_pairs:
            if wp.observer_grain != fs.observer_grain:
                raise ComputedLedgerError(
                    f"{bundle.premise_id}: witness grain {wp.observer_grain!r} != {fs.observer_grain!r}"
                )
            if wp.trace_id_a == wp.trace_id_b:
                raise ComputedLedgerError(
                    f"{bundle.premise_id}: FiberWitnessPair must compare distinct trace IDs, got {wp.trace_id_a!r}"
                )
            if wp.trace_id_a not in fs.source_records or wp.trace_id_b not in fs.source_records:
                raise ComputedLedgerError(
                    f"{bundle.premise_id}: FiberWitnessPair ({wp.trace_id_a}, {wp.trace_id_b}) "
                    "missing from source_records"
                )
            rec_a = fs.source_records[wp.trace_id_a]
            rec_b = fs.source_records[wp.trace_id_b]
            real_obs_a = fs.grain_fn(rec_a)
            real_obs_b = fs.grain_fn(rec_b)
            real_out_a = bool(fs.outcome_fn(rec_a))
            real_out_b = bool(fs.outcome_fn(rec_b))
            if real_obs_a != wp.obs_a or real_obs_b != wp.obs_b or real_obs_a != real_obs_b:
                raise ComputedLedgerError(
                    f"{bundle.premise_id}: FiberWitnessPair ({wp.trace_id_a}, {wp.trace_id_b}) "
                    "recomputed observables disagree or do not match wp.obs_a/b"
                )
            if real_out_a != bool(wp.outcome_a) or real_out_b != bool(wp.outcome_b) or real_out_a == real_out_b:
                raise ComputedLedgerError(
                    f"{bundle.premise_id}: FiberWitnessPair ({wp.trace_id_a}, {wp.trace_id_b}) "
                    "recomputed outcomes disagree or fail separation"
                )
            valid_witnesses.append(wp)

    # Evaluate matched-control drift mechanically from raw control arrays or booleans.
    control_drifted = False
    control_event_count: int | None = None
    control_mean_shift: float | None = None
    if attr is not None:
        if attr.missing_count < 0:
            raise ComputedLedgerError(f"{bundle.premise_id}: attribution missing_count must be >= 0")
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

    # Evaluate sequential stream eagerly so any refutation takes precedence over blockers or ARCH_ENFORCED.
    seq_res: EProcessResult | None = None
    if seq is not None and len(seq.observations) > 0:
        seq_res = _run_ville_from_evidence(seq)

    combined_missing = max(
        st.missing_count if st is not None else 0,
        attr.missing_count if attr is not None else 0,
    )
    if (
        st is not None
        and attr is not None
        and attr.total_count > 0
        and (st_n_complete + combined_missing) != attr.total_count
    ):
        raise ComputedLedgerError(
            f"{bundle.premise_id}: denominator mismatch (complete={st_n_complete} + "
            f"missing={combined_missing} != total_count={attr.total_count})"
        )

    base: dict[str, Any] = {
        "premise_id": bundle.premise_id,
        "statement": bundle.statement,
        "lean_ref": bundle.lean_ref,
        "observer_grain": bundle.observer_grain,
        "evidence_basis": bundle.evidence_basis,
        "computed_from_raw_data": True,
        "extra_metrics": dict(bundle.extra_metrics),
    }

    # Strict anti-hiding precedence: ALL observed refutations & fiber splits run BEFORE blockers
    # or ARCH_ENFORCED, so conflicting streams/missingness can NEVER mask a failure or pass ARCH_ENFORCED.
    # 1. Deterministic structural check violation -> ONLINE_REFUTED
    if st is not None and st_n_violations > 0:
        base["bucket"] = "ONLINE_REFUTED"
        base["method"] = "deterministic_structural_check"
        base["n_complete"] = st_n_complete
        base["n_violations"] = st_n_violations
        base["missing_count"] = combined_missing
        base["planted_control_tested"] = st_planted_tested
        base["planted_control_caught"] = st_planted_caught
        base["violation_witnesses"] = st_violation_witnesses[:10]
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

    # 3. Sequential Ville e-process refutation beats attribution blockers and structural passes!
    if seq is not None and seq_res is not None and seq_res.refuted:
        res = seq_res
        base["method"] = res.method
        base["alpha"] = str(seq.alpha)
        base["threshold"] = str(Fraction(1) / seq.alpha)
        base["n_observations"] = res.n_steps
        base["e_value"] = res.e_value
        base["max_e"] = res.max_e
        base["final_log_e"] = res.final_log_e
        base["max_log_e"] = res.max_log_e
        base["ville_is_conditional_null_not_pathwise_MonitorSound"] = True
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

    # 4. Unmeasured requirements -> UNKNOWN_UNRESOLVED
    if attr is not None and attr.unmeasured_requirements:
        base["bucket"] = "UNKNOWN_UNRESOLVED"
        base["unresolved_reason"] = "unmeasured_requirements"
        base["unmeasured_requirements"] = list(attr.unmeasured_requirements)
        base["missing_count"] = combined_missing
        base["total_count"] = attr.total_count
        return base

    # 5. Mechanically evaluated matched-control drift -> UNKNOWN_UNRESOLVED
    if attr is not None and control_drifted:
        base["bucket"] = "UNKNOWN_UNRESOLVED"
        base["unresolved_reason"] = "matched_control_drifted"
        base["control_name"] = attr.control_name
        base["control_drift_detail"] = attr.control_drift_detail
        if control_event_count is not None:
            base["control_event_count"] = control_event_count
        if control_mean_shift is not None:
            base["control_mean_shift"] = control_mean_shift
        base["missing_count"] = combined_missing
        base["total_count"] = attr.total_count
        return base

    # 6. Combined missingness blocks universal certification
    if combined_missing > 0:
        base["bucket"] = "UNKNOWN_UNRESOLVED"
        if st is not None:
            base["unresolved_reason"] = "missing_receipts_block_universal_claim"
            base["n_complete"] = st_n_complete
            base["mechanism"] = st.mechanism
            base["scope_condition"] = st.scope_condition
        elif seq is not None and seq_res is not None:
            base["unresolved_reason"] = "incomplete_observations_no_refutation"
            base["total_count"] = attr.total_count if attr is not None else 0
        else:
            base["unresolved_reason"] = "missing_receipts"
            base["total_count"] = attr.total_count if attr is not None else 0
        base["missing_count"] = combined_missing
        return base

    # 7. Deterministic structural check (0 violations, 0 missing, no refuting seq/blockers):
    if st is not None:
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

    # 8. Unrefuted sequential Ville e-process classification
    if seq is not None:
        if seq_res is None:
            base["bucket"] = "UNKNOWN_UNRESOLVED"
            base["unresolved_reason"] = "empty_observation_stream"
            return base
        res = seq_res
        base["method"] = res.method
        base["alpha"] = str(seq.alpha)
        base["threshold"] = str(Fraction(1) / seq.alpha)
        base["n_observations"] = res.n_steps
        base["e_value"] = res.e_value
        base["max_e"] = res.max_e
        base["final_log_e"] = res.final_log_e
        base["max_log_e"] = res.max_log_e
        base["ville_is_conditional_null_not_pathwise_MonitorSound"] = True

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
