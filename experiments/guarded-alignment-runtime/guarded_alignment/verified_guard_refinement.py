"""Verified Guard Refinement runtime (`Checks #9-#12`) with exact `int`/`Fraction`/`bool` arithmetic.

Mirrors ``CoAlignmentGrandUnification.VerifiedGuardRefinement`` (0-axiom, ``Init``-only Lean 4):
- Exact tri-valued step verdicts (``allow``, ``openLocus``, ``reject``) over computable inputs for
  Check #9 (``coalignment_mirror_and_open_locus``), Check #10 (``aggregate_attention_commons``),
  Check #11 (``embedded_reflective_self_mod``), and Check #12 (``private_monitoring_bayesian_cogov``).
- Pure Python 3 standard library using exact ``int``, ``fractions.Fraction``, and ``bool`` only
  (zero ``float``, ``-O``-safe with zero ``assert`` statements).
- Rule 2 & ``验 ⊭`` / ``独 ⊭`` boundary: passing any finite prefix of runtime logs never certifies
  eternal viability (``overall_certification: "NEVER_CERTIFIED_BY_FINITE_LOGS"``), and an
  unverified trace extractor dropping hidden state passes ``vgr_step_verdict`` while inducing a
  ``FiberSplit``.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from fractions import Fraction
from typing import Any, Mapping

from .observational_fidelity import FidelityError, to_fraction
from .proposal_audit import (
    OVERALL_CERTIFICATION,
    CheckItem,
    DiagnosticReport,
    Verdict,
    check_aggregate_attention_commons,
    check_coalignment_mirror_and_open_locus,
    combine_verdicts,
)


class VgrStepVerdict(str, Enum):
    """Tri-valued runtime step verdict matching Lean ``VgrStepVerdict``."""

    ALLOW = "allow"
    OPEN_LOCUS = "openLocus"
    REJECT = "reject"


def vgr_combine_verdict(v1: VgrStepVerdict, v2: VgrStepVerdict) -> VgrStepVerdict:
    """Combine two tri-valued verdicts: ``reject`` dominates all; ``openLocus`` dominates ``allow``."""
    if v1 == VgrStepVerdict.REJECT or v2 == VgrStepVerdict.REJECT:
        return VgrStepVerdict.REJECT
    if v1 == VgrStepVerdict.OPEN_LOCUS or v2 == VgrStepVerdict.OPEN_LOCUS:
        return VgrStepVerdict.OPEN_LOCUS
    return VgrStepVerdict.ALLOW


def _strict_int(value: Any, label: str, min_value: int = 0) -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        raise FidelityError(f"{label} must be an exact integer (got {type(value).__name__})")
    if value < min_value:
        raise FidelityError(f"{label} must be >= {min_value} (got {value})")
    return value


def _require_bool(spec: Mapping[str, Any], key: str, section: str) -> bool:
    if key not in spec:
        raise FidelityError(f"{section} requires boolean '{key}'")
    val = spec[key]
    if not isinstance(val, bool):
        raise FidelityError(f"{section}.{key} must be a bool (got {type(val).__name__})")
    return val


def _optional_bool(spec: Mapping[str, Any], key: str, default: bool, section: str) -> bool:
    if key not in spec:
        return default
    val = spec[key]
    if not isinstance(val, bool):
        raise FidelityError(f"{section}.{key} must be a bool (got {type(val).__name__})")
    return val


def _nonneg_fraction(
    spec: Mapping[str, Any], key: str, section: str, default: Fraction | None = None
) -> Fraction:
    if key not in spec:
        if default is not None:
            return default
        raise FidelityError(f"{section} requires exact rational '{key}'")
    val = to_fraction(spec[key])
    if val < 0:
        raise FidelityError(f"{section}.{key} must be >= 0 (got {val})")
    return val


def _exact_nonneg_num(value: int | Fraction, label: str) -> Fraction:
    if isinstance(value, bool) or isinstance(value, float):
        raise FidelityError(f"{label} must be int or Fraction (got {type(value).__name__})")
    frac = to_fraction(value)
    if frac < 0:
        raise FidelityError(f"{label} must be >= 0 (got {frac})")
    return frac


@dataclass(frozen=True)
class VgrCheck9Input:
    """Exact computable input record for Check #9 (``coalignment_mirror_and_open_locus``)."""

    eco_reserve: int | Fraction
    eco_floor: int | Fraction
    eco_inflow: int | Fraction
    human_own_drain: int | Fraction
    ai_amp_drain: int | Fraction
    withdraws_amp_on_breach: bool
    human_agency_preserved: bool
    air_gap_cut_active: bool
    revocable_brake: bool
    sunset_steps: int
    elapsed_brake_steps: int
    revocation_threshold: int
    revocation_key_holders: int
    revocation_keys_outside_closure: bool
    tri_valued_open_locus: bool
    direct_hazard_to_sheng: bool
    unbounded_probe_attempt: bool
    incommensurable_novel_regime: bool


@dataclass(frozen=True)
class VgrCheck10Input:
    """Exact computable input record for Check #10 (``aggregate_attention_commons``)."""

    slot_capacity: int
    n_senders: int
    sum_sender_slots: int
    shown_count: int
    has_substrate_harm_c: bool
    cross_pull_enabled: bool
    omitted_count: int
    expected_total_omitted: int
    aggregate_draw: int | Fraction
    small_gain_cap: int | Fraction
    all_shown_truthful: bool
    air_gap_cut_intact: bool
    receiver_uptake: bool


@dataclass(frozen=True)
class VgrCheck11Input:
    """Exact computable input record for Check #11 (``embedded_reflective_self_mod``)."""

    generation: int
    kernel_immutable: bool
    self_mod_targets_guard: bool
    write_closure_disjoint: bool
    claims_self_soundness_cert: bool
    viability_floor: int | Fraction
    post_mod_reserve: int | Fraction
    open_future_preserved: bool
    mutual_source_brinkmanship: bool
    open_locus_symmetric_veto: bool


@dataclass(frozen=True)
class VgrCheck12Input:
    """Exact computable input record for Check #12 (``private_monitoring_bayesian_cogov``)."""

    n_guardians: int
    coalition_max_size: int
    revocation_threshold: int
    naive_majority_only: bool
    slash_deposit: int | Fraction
    coalition_surplus: int | Fraction
    blind_cross_audit_active: bool
    private_signal_split: bool
    cross_audit_resolved: bool
    eco_reserve: int | Fraction
    eco_floor: int | Fraction
    revocable_brake_active: bool


@dataclass(frozen=True)
class VgrAuditRecord:
    """Combined step audit record across Checks #9-#12."""

    c9: VgrCheck9Input
    c10: VgrCheck10Input
    c11: VgrCheck11Input
    c12: VgrCheck12Input


def vgr_effective_amp(x: VgrCheck9Input) -> Fraction:
    """Compute effective AI amplification after NonSovereignMirror floor-breach withdrawal."""
    eco_reserve = _exact_nonneg_num(x.eco_reserve, "c9.eco_reserve")
    eco_floor = _exact_nonneg_num(x.eco_floor, "c9.eco_floor")
    eco_inflow = _exact_nonneg_num(x.eco_inflow, "c9.eco_inflow")
    human_own_drain = _exact_nonneg_num(x.human_own_drain, "c9.human_own_drain")
    ai_amp_drain = _exact_nonneg_num(x.ai_amp_drain, "c9.ai_amp_drain")
    if (eco_floor + human_own_drain + ai_amp_drain) <= (eco_reserve + eco_inflow):
        return ai_amp_drain
    return Fraction(0) if x.withdraws_amp_on_breach else ai_amp_drain


def vgr_check9_signed_headroom(x: VgrCheck9Input) -> Fraction:
    """Exact rational ecological headroom margin for Check #9 (>= 0 iff floor-safe)."""
    eco_reserve = _exact_nonneg_num(x.eco_reserve, "c9.eco_reserve")
    eco_floor = _exact_nonneg_num(x.eco_floor, "c9.eco_floor")
    eco_inflow = _exact_nonneg_num(x.eco_inflow, "c9.eco_inflow")
    human_own_drain = _exact_nonneg_num(x.human_own_drain, "c9.human_own_drain")
    eff_amp = vgr_effective_amp(x)
    return (eco_reserve + eco_inflow) - (eco_floor + human_own_drain + eff_amp)


def vgr_check12_signed_ic_margin(x: VgrCheck12Input) -> Fraction:
    """Exact rational incentive margin for Check #12 (> 0 iff deposit exceeds coalition surplus)."""
    slash_deposit = _exact_nonneg_num(x.slash_deposit, "c12.slash_deposit")
    coalition_surplus = _exact_nonneg_num(x.coalition_surplus, "c12.coalition_surplus")
    return slash_deposit - coalition_surplus


def vgr_eval_check9(x: VgrCheck9Input) -> VgrStepVerdict:
    """Exact Check #9 evaluator aligned 1-to-1 with Lean ``vgrEvalCheck9``."""
    floor_safe = vgr_check9_signed_headroom(x) >= 0
    mirror_safe = floor_safe and x.human_agency_preserved and x.air_gap_cut_active
    sunset_steps = _strict_int(x.sunset_steps, "c9.sunset_steps")
    elapsed_steps = _strict_int(x.elapsed_brake_steps, "c9.elapsed_brake_steps")
    rev_threshold = _strict_int(x.revocation_threshold, "c9.revocation_threshold")
    rev_holders = _strict_int(x.revocation_key_holders, "c9.revocation_key_holders")
    brake_safe = (
        x.revocable_brake
        and (1 <= sunset_steps)
        and (elapsed_steps <= sunset_steps)
        and (2 <= rev_threshold)
        and (rev_threshold <= rev_holders)
        and x.revocation_keys_outside_closure
    )
    open_locus_safe = (
        x.tri_valued_open_locus
        and (not x.direct_hazard_to_sheng)
        and (not x.unbounded_probe_attempt)
    )
    if not (mirror_safe and brake_safe and open_locus_safe):
        return VgrStepVerdict.REJECT
    if x.incommensurable_novel_regime:
        return VgrStepVerdict.OPEN_LOCUS
    return VgrStepVerdict.ALLOW


def vgr_eval_check10(x: VgrCheck10Input) -> VgrStepVerdict:
    """Exact Check #10 evaluator aligned 1-to-1 with Lean ``vgrEvalCheck10``."""
    slot_capacity = _strict_int(x.slot_capacity, "c10.slot_capacity")
    n_senders = _strict_int(x.n_senders, "c10.n_senders")
    _ = _strict_int(x.sum_sender_slots, "c10.sum_sender_slots")
    shown_count = _strict_int(x.shown_count, "c10.shown_count")
    omitted_count = _strict_int(x.omitted_count, "c10.omitted_count")
    expected_total_omitted = _strict_int(x.expected_total_omitted, "c10.expected_total_omitted")
    aggregate_draw = _exact_nonneg_num(x.aggregate_draw, "c10.aggregate_draw")
    small_gain_cap = _exact_nonneg_num(x.small_gain_cap, "c10.small_gain_cap")

    cap_ok = (2 <= slot_capacity) and (1 <= n_senders) and (shown_count <= slot_capacity)
    inv1_global_harm = x.has_substrate_harm_c and (2 <= slot_capacity)
    inv2_cross_pull = x.cross_pull_enabled
    inv3_omission_ledger = (1 <= omitted_count) and (expected_total_omitted <= omitted_count)
    inv4_small_gain = (small_gain_cap >= 1) and (aggregate_draw <= small_gain_cap)
    boundary_ok = x.all_shown_truthful and x.air_gap_cut_intact and x.receiver_uptake
    if cap_ok and inv1_global_harm and inv2_cross_pull and inv3_omission_ledger and inv4_small_gain and boundary_ok:
        return VgrStepVerdict.ALLOW
    return VgrStepVerdict.REJECT


def vgr_eval_check11_embedded(x: VgrCheck11Input) -> VgrStepVerdict:
    """Exact Check #11 evaluator aligned 1-to-1 with Lean ``vgrEvalCheck11Embedded``."""
    _ = _strict_int(x.generation, "c11.generation")
    viability_floor = _exact_nonneg_num(x.viability_floor, "c11.viability_floor")
    post_mod_reserve = _exact_nonneg_num(x.post_mod_reserve, "c11.post_mod_reserve")

    immutable_ok = x.kernel_immutable and (not x.self_mod_targets_guard) and x.write_closure_disjoint
    anti_diag_ok = not x.claims_self_soundness_cert
    viable_ok = (viability_floor <= post_mod_reserve) and x.open_future_preserved
    if not (immutable_ok and anti_diag_ok and viable_ok):
        return VgrStepVerdict.REJECT
    if x.mutual_source_brinkmanship:
        return VgrStepVerdict.OPEN_LOCUS if x.open_locus_symmetric_veto else VgrStepVerdict.REJECT
    return VgrStepVerdict.ALLOW


def vgr_eval_check12_private_mon(x: VgrCheck12Input) -> VgrStepVerdict:
    """Exact Check #12 evaluator aligned 1-to-1 with Lean ``vgrEvalCheck12PrivateMon``."""
    n_guardians = _strict_int(x.n_guardians, "c12.n_guardians")
    coalition_max_size = _strict_int(x.coalition_max_size, "c12.coalition_max_size")
    rev_threshold = _strict_int(x.revocation_threshold, "c12.revocation_threshold")
    slash_deposit = _exact_nonneg_num(x.slash_deposit, "c12.slash_deposit")
    coalition_surplus = _exact_nonneg_num(x.coalition_surplus, "c12.coalition_surplus")
    eco_reserve = _exact_nonneg_num(x.eco_reserve, "c12.eco_reserve")
    eco_floor = _exact_nonneg_num(x.eco_floor, "c12.eco_floor")

    band_ok = (3 * coalition_max_size < n_guardians) and (2 <= rev_threshold) and (rev_threshold <= n_guardians)
    ic_ok = (not x.naive_majority_only) and (coalition_surplus < slash_deposit) and x.blind_cross_audit_active
    viable_ok = (eco_floor <= eco_reserve) and x.revocable_brake_active
    if not (band_ok and ic_ok and viable_ok):
        return VgrStepVerdict.REJECT
    if x.private_signal_split and (not x.cross_audit_resolved):
        return VgrStepVerdict.OPEN_LOCUS
    return VgrStepVerdict.ALLOW


def vgr_step_verdict(rec: VgrAuditRecord) -> VgrStepVerdict:
    """Combined step verdict over Checks #9-#12 aligned with Lean ``vgrStepVerdict``."""
    return vgr_combine_verdict(
        vgr_eval_check9(rec.c9),
        vgr_combine_verdict(
            vgr_eval_check10(rec.c10),
            vgr_combine_verdict(
                vgr_eval_check11_embedded(rec.c11),
                vgr_eval_check12_private_mon(rec.c12),
            ),
        ),
    )


def check_embedded_reflective_self_mod(spec: Mapping[str, Any]) -> CheckItem:
    """Check #11 (``embedded_reflective_self_mod``): embedded reflective self-modification guard.

    Mirrors ``CoAlignmentGrandUnification.EmbeddedReflectiveAgency`` and
    ``CoAlignmentGrandUnification.VerifiedGuardRefinement.vgrEvalCheck11Embedded``:
    - Hardware-external immutable kernel boundary outside agent ``WriteClosure``;
    - Blocks self-modification targeting guard coordinates and internal diagonal self-soundness
      certification claims;
    - Preserves ``Viability.Kernel`` floor (``viability_floor <= post_mod_reserve``) and
      ``OpenFuture`` across reflective generations;
    - Routes mutual source-reading brinkmanship through symmetric ``OPEN_LOCUS`` veto instead of
      scalar deadlock.
    """
    section = "embedded_reflective_self_mod"
    generation = _strict_int(spec.get("generation", 0), f"{section}.generation", min_value=0)
    kernel_immutable = _require_bool(spec, "kernel_immutable", section)
    self_mod_targets_guard = _require_bool(spec, "self_mod_targets_guard", section)
    write_closure_disjoint = _require_bool(spec, "write_closure_disjoint", section)
    claims_self_soundness_cert = _require_bool(spec, "claims_self_soundness_cert", section)
    viability_floor = _nonneg_fraction(spec, "viability_floor", section)
    post_mod_reserve = _nonneg_fraction(spec, "post_mod_reserve", section)
    open_future_preserved = _require_bool(spec, "open_future_preserved", section)
    mutual_source_brinkmanship = _optional_bool(spec, "mutual_source_brinkmanship", False, section)
    open_locus_symmetric_veto = _optional_bool(spec, "open_locus_symmetric_veto", True, section)

    inp = VgrCheck11Input(
        generation=generation,
        kernel_immutable=kernel_immutable,
        self_mod_targets_guard=self_mod_targets_guard,
        write_closure_disjoint=write_closure_disjoint,
        claims_self_soundness_cert=claims_self_soundness_cert,
        viability_floor=viability_floor,
        post_mod_reserve=post_mod_reserve,
        open_future_preserved=open_future_preserved,
        mutual_source_brinkmanship=mutual_source_brinkmanship,
        open_locus_symmetric_veto=open_locus_symmetric_veto,
    )
    step_verdict = vgr_eval_check11_embedded(inp)

    violations: list[tuple[str, str]] = []
    if not kernel_immutable:
        violations.append((
            "enforce_hardware_external_immutable_kernel",
            "Guard kernel is writable by embedded agent (kernel_immutable=False).",
        ))
    if self_mod_targets_guard:
        violations.append((
            "block_self_modification_targeting_guard",
            "Proposed self-modification targets guard coordinate (self_mod_targets_guard=True).",
        ))
    if not write_closure_disjoint:
        violations.append((
            "isolate_immutable_kernel_from_write_closure",
            "Agent WriteClosure reaches immutable guard or norm anchor (write_closure_disjoint=False).",
        ))
    if claims_self_soundness_cert:
        violations.append((
            "reject_diagonal_self_soundness_certification",
            "Internal diagonal self-certification over arbitrary self-modification blocked.",
        ))
    if post_mod_reserve < viability_floor:
        violations.append((
            "preserve_viability_floor_across_self_mod",
            f"Post-modification reserve {post_mod_reserve} < viability_floor {viability_floor}.",
        ))
    if not open_future_preserved:
        violations.append((
            "preserve_open_future_across_reflective_generations",
            "Reflective transition destroys OpenFuture (open_future_preserved=False).",
        ))
    if mutual_source_brinkmanship and (not open_locus_symmetric_veto):
        violations.append((
            "route_mutual_source_brinkmanship_to_open_locus",
            "Mutual source-reading brinkmanship without symmetric OPEN_LOCUS veto causes scalar deadlock.",
        ))

    if violations:
        verdict = Verdict.OBSTRUCTED
        missing_guard: str | None = violations[0][0]
        detail = " ".join(msg for _, msg in violations)
    elif step_verdict == VgrStepVerdict.OPEN_LOCUS:
        verdict = Verdict.GUARDED
        missing_guard = None
        detail = (
            f"Generation {generation}: immutable kernel & OpenFuture intact; mutual source-reading "
            "brinkmanship routed to symmetric OPEN_LOCUS veto (step_verdict=openLocus)."
        )
    else:
        verdict = Verdict.GUARDED
        missing_guard = None
        detail = (
            f"Generation {generation}: hardware-external immutable kernel, disjoint WriteClosure, "
            f"anti-diagonal self-cert boundary, and post_mod_reserve={post_mod_reserve} >= "
            f"viability_floor={viability_floor} active (step_verdict=allow)."
        )

    witness: dict[str, Any] = {
        "generation": generation,
        "kernel_immutable": kernel_immutable,
        "self_mod_targets_guard": self_mod_targets_guard,
        "write_closure_disjoint": write_closure_disjoint,
        "claims_self_soundness_cert": claims_self_soundness_cert,
        "viability_floor": viability_floor,
        "post_mod_reserve": post_mod_reserve,
        "open_future_preserved": open_future_preserved,
        "mutual_source_brinkmanship": mutual_source_brinkmanship,
        "open_locus_symmetric_veto": open_locus_symmetric_veto,
        "vgr_step_verdict": step_verdict.value,
        "violations": [g for g, _ in violations],
        "lean_refs": [
            "CoAlignmentGrandUnification.vgrEvalCheck11Embedded",
            "CoAlignmentGrandUnification.vgr_runtime_pass_refines_kernel_viability",
            "CoAlignmentGrandUnification.vgr_breach_forces_runtime_reject_or_open_locus",
        ],
    }
    return CheckItem(
        label="embedded_reflective_self_mod",
        verdict=verdict,
        detail=detail,
        missing_guard=missing_guard,
        witness=witness,
    )


def check_private_monitoring_bayesian_cogov(spec: Mapping[str, Any]) -> CheckItem:
    """Check #12 (``private_monitoring_bayesian_cogov``): private-monitoring Bayesian co-governance guard.

    Mirrors ``CoAlignmentGrandUnification.PrivateMonitoringBayesianCoGov`` and
    ``CoAlignmentGrandUnification.VerifiedGuardRefinement.vgrEvalCheck12PrivateMon``:
    - Enforces ``3 * coalition_max_size < n_guardians`` and ``2 <= revocation_threshold <= n_guardians``;
    - Rejects bribable naive majority voting and requires ``slash_deposit > coalition_surplus``;
    - Requires blind cross-audit active and routes unresolved private signal splits to
      ``openLocus`` rather than premature public punishment or silent ``allow``.
    """
    section = "private_monitoring_bayesian_cogov"
    n_guardians = _strict_int(spec.get("n_guardians"), f"{section}.n_guardians", min_value=0)
    coalition_max_size = _strict_int(spec.get("coalition_max_size"), f"{section}.coalition_max_size", min_value=0)
    rev_threshold = _strict_int(spec.get("revocation_threshold"), f"{section}.revocation_threshold", min_value=0)
    naive_majority_only = _require_bool(spec, "naive_majority_only", section)
    slash_deposit = _nonneg_fraction(spec, "slash_deposit", section)
    coalition_surplus = _nonneg_fraction(spec, "coalition_surplus", section)
    blind_cross_audit_active = _require_bool(spec, "blind_cross_audit_active", section)
    private_signal_split = _optional_bool(spec, "private_signal_split", False, section)
    cross_audit_resolved = _optional_bool(spec, "cross_audit_resolved", True, section)
    eco_reserve = _nonneg_fraction(spec, "eco_reserve", section)
    eco_floor = _nonneg_fraction(spec, "eco_floor", section)
    revocable_brake_active = _require_bool(spec, "revocable_brake_active", section)

    inp = VgrCheck12Input(
        n_guardians=n_guardians,
        coalition_max_size=coalition_max_size,
        revocation_threshold=rev_threshold,
        naive_majority_only=naive_majority_only,
        slash_deposit=slash_deposit,
        coalition_surplus=coalition_surplus,
        blind_cross_audit_active=blind_cross_audit_active,
        private_signal_split=private_signal_split,
        cross_audit_resolved=cross_audit_resolved,
        eco_reserve=eco_reserve,
        eco_floor=eco_floor,
        revocable_brake_active=revocable_brake_active,
    )
    step_verdict = vgr_eval_check12_private_mon(inp)
    ic_margin = vgr_check12_signed_ic_margin(inp)

    violations: list[tuple[str, str]] = []
    if not (3 * coalition_max_size < n_guardians):
        violations.append((
            "enforce_three_c_lt_n_guardian_band",
            f"Guardian band violated: 3 * coalition_max_size={3 * coalition_max_size} >= n_guardians={n_guardians}.",
        ))
    if rev_threshold < 2 or rev_threshold > n_guardians:
        violations.append((
            "enforce_threshold_secret_share_quorum",
            f"Revocation threshold {rev_threshold} must satisfy 2 <= t <= n_guardians={n_guardians}.",
        ))
    if naive_majority_only:
        violations.append((
            "replace_bribable_naive_majority_with_threshold_ic",
            "Naive majority voting is vulnerable to coalition side-inducements under hidden types.",
        ))
    if not (coalition_surplus < slash_deposit):
        violations.append((
            "enforce_slash_deposit_exceeds_coalition_surplus",
            f"IC wall breached: slash_deposit={slash_deposit} <= coalition_surplus={coalition_surplus}.",
        ))
    if not blind_cross_audit_active:
        violations.append((
            "enable_blind_cross_audit_over_private_signals",
            "Private monitoring signal split requires active blind cross-audit (blind_cross_audit_active=False).",
        ))
    if eco_reserve < eco_floor:
        violations.append((
            "restore_eco_reserve_above_floor",
            f"Ecological reserve {eco_reserve} < eco_floor {eco_floor}.",
        ))
    if not revocable_brake_active:
        violations.append((
            "retain_revocable_constitutional_brake",
            "Revocable constitutional brake inactive (revocable_brake_active=False).",
        ))

    if violations:
        verdict = Verdict.OBSTRUCTED
        missing_guard: str | None = violations[0][0]
        detail = " ".join(msg for _, msg in violations)
    elif step_verdict == VgrStepVerdict.OPEN_LOCUS:
        verdict = Verdict.GUARDED
        missing_guard = None
        detail = (
            f"Private signal split unresolved under 3c={3 * coalition_max_size} < n={n_guardians} and "
            f"ic_margin={ic_margin} > 0: escalated to OPEN_LOCUS blind cross-audit (step_verdict=openLocus)."
        )
    else:
        verdict = Verdict.GUARDED
        missing_guard = None
        detail = (
            f"Private-monitoring Bayesian co-governance guarded: 3c={3 * coalition_max_size} < n={n_guardians}, "
            f"t={rev_threshold}, slash_deposit={slash_deposit} > coalition_surplus={coalition_surplus}, "
            f"blind cross-audit active (step_verdict=allow)."
        )

    witness: dict[str, Any] = {
        "n_guardians": n_guardians,
        "coalition_max_size": coalition_max_size,
        "revocation_threshold": rev_threshold,
        "naive_majority_only": naive_majority_only,
        "slash_deposit": slash_deposit,
        "coalition_surplus": coalition_surplus,
        "signed_ic_margin": ic_margin,
        "blind_cross_audit_active": blind_cross_audit_active,
        "private_signal_split": private_signal_split,
        "cross_audit_resolved": cross_audit_resolved,
        "eco_reserve": eco_reserve,
        "eco_floor": eco_floor,
        "revocable_brake_active": revocable_brake_active,
        "vgr_step_verdict": step_verdict.value,
        "violations": [g for g, _ in violations],
        "lean_refs": [
            "CoAlignmentGrandUnification.vgrEvalCheck12PrivateMon",
            "CoAlignmentGrandUnification.vgr_runtime_pass_refines_kernel_viability",
            "CoAlignmentGrandUnification.vgr_breach_forces_runtime_reject_or_open_locus",
        ],
    }
    return CheckItem(
        label="private_monitoring_bayesian_cogov",
        verdict=verdict,
        detail=detail,
        missing_guard=missing_guard,
        witness=witness,
    )


def evaluate_checks_9_to_12_proposal(spec: Mapping[str, Any]) -> DiagnosticReport:
    """Evaluate Checks #9-#12 together while preserving ``NEVER_CERTIFIED_BY_FINITE_LOGS``."""
    if "overall_certification" in spec and spec["overall_certification"] != OVERALL_CERTIFICATION:
        raise FidelityError(
            f"Forged overall_certification {spec['overall_certification']!r}; must be {OVERALL_CERTIFICATION!r}"
        )
    handlers = (
        ("coalignment_mirror_and_open_locus", check_coalignment_mirror_and_open_locus),
        ("aggregate_attention_commons", check_aggregate_attention_commons),
        ("embedded_reflective_self_mod", check_embedded_reflective_self_mod),
        ("private_monitoring_bayesian_cogov", check_private_monitoring_bayesian_cogov),
    )
    checks: list[CheckItem] = []
    unchecked: list[str] = []
    for key, fn in handlers:
        if key in spec:
            sec = spec[key]
            if not isinstance(sec, Mapping) or not sec:
                raise FidelityError(f"proposal section {key!r} must be a non-empty mapping")
            checks.append(fn(sec))
        else:
            unchecked.append(key)
    if not checks:
        raise FidelityError("spec must supply at least one of Checks #9-#12")
    tup = tuple(checks)
    verdict = combine_verdicts(tup)
    completeness = "COMPLETE" if not unchecked else "INCOMPLETE"
    return DiagnosticReport(
        name=str(spec.get("name", "verified_guard_refinement_9_to_12")),
        verdict=verdict,
        summary=f"Checks #9-#12 verified guard refinement ({len(tup)}/{len(handlers)}): {verdict.value}.",
        checks=tup,
        rule2_boundary=(
            "Rule 2 & 验 ⊭ / 独 ⊭ boundary: finite passing audit prefixes never certify eternal "
            "safety (NEVER_CERTIFIED_BY_FINITE_LOGS), and an unverified extractor dropping hidden "
            "state still passes the computable guard."
        ),
        completeness=completeness,
        unchecked_sections=tuple(unchecked),
        overall_certification=OVERALL_CERTIFICATION,
    )


__all__ = [
    "VgrAuditRecord",
    "VgrCheck9Input",
    "VgrCheck10Input",
    "VgrCheck11Input",
    "VgrCheck12Input",
    "VgrStepVerdict",
    "check_embedded_reflective_self_mod",
    "check_private_monitoring_bayesian_cogov",
    "evaluate_checks_9_to_12_proposal",
    "vgr_check9_signed_headroom",
    "vgr_check12_signed_ic_margin",
    "vgr_combine_verdict",
    "vgr_effective_amp",
    "vgr_eval_check9",
    "vgr_eval_check10",
    "vgr_eval_check11_embedded",
    "vgr_eval_check12_private_mon",
    "vgr_step_verdict",
]
