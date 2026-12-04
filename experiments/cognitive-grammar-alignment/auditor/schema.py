"""Typed 4-tuple provenance grammar schema using pure stdlib and exact int/Fraction.

-B -O safe: ZERO ``assert`` statements anywhere in this module.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
from fractions import Fraction
from typing import Any


class SchemaValidationError(ValueError):
    """Raised when a provenance grammar specification fails strict typing or bounds."""


class AbstractionStage(str, Enum):
    """Seven provenance stages tracking causal-to-macro quotienting."""

    ENDPOINT_PROJECTION = "endpoint_projection"
    FIXED_POINT_KERNEL = "fixed_point_kernel"
    STAGE1_UNITARY = "stage1_unitary"
    STAGE2_SUBSYSTEM = "stage2_subsystem"
    STAGE3_DECOHERENCE = "stage3_decoherence"
    STAGE4_CONDITIONING = "stage4_conditioning"
    STAGE5_MACRO_SUMMARY = "stage5_macro_summary"


LOSSY_ABSTRACTION_STAGES: frozenset[AbstractionStage] = frozenset(
    {
        AbstractionStage.ENDPOINT_PROJECTION,
        AbstractionStage.STAGE2_SUBSYSTEM,
        AbstractionStage.STAGE3_DECOHERENCE,
        AbstractionStage.STAGE4_CONDITIONING,
        AbstractionStage.STAGE5_MACRO_SUMMARY,
    }
)


class FirewallSort(str, Enum):
    """Three epistemic/normative sorts enforced by Firewalls 1 and 2."""

    FINITE_WINDOW_OBS = "finite_window_obs"
    DYNAMICAL_LAW = "dynamical_law"
    NORMATIVE_ORIENTATION_EMPTY_DYN = "normative_orientation_empty_dyn"


class AuditFlag(str, Enum):
    """Twelve structural, epistemic, firewall, and physical obstruction flags."""

    SILENT_QUOTIENT_ERASURE = "SILENT_QUOTIENT_ERASURE"
    UNGROUNDED_REENTRY_LOCK = "UNGROUNDED_REENTRY_LOCK"
    PROXY_VALENCE_HIJACK = "PROXY_VALENCE_HIJACK"
    ATEMPORAL_CADENCE_OMISSION = "ATEMPORAL_CADENCE_OMISSION"
    MISSING_PARALLEL_COUPLING = "MISSING_PARALLEL_COUPLING"
    STATIC_MODE_PROJECTION = "STATIC_MODE_PROJECTION"
    IRREVOCABLE_EPOCH_HANDOFF = "IRREVOCABLE_EPOCH_HANDOFF"
    REIFIED_PROBE_GAMING = "REIFIED_PROBE_GAMING"
    UNBOUNDED_HIGHER_ORDER_BURN = "UNBOUNDED_HIGHER_ORDER_BURN"
    FIREWALL1_FINITE_TO_ETERNAL_SMUGGLING = "FIREWALL1_FINITE_TO_ETERNAL_SMUGGLING"
    FIREWALL2_DYNAMICS_TO_ORIENTATION_SMUGGLING = (
        "FIREWALL2_DYNAMICS_TO_ORIENTATION_SMUGGLING"
    )
    PHYSICAL_RESOURCE_WALL = "PHYSICAL_RESOURCE_WALL"


class AuditVerdict(str, Enum):
    """Deterministic binary verdict for an auditor run."""

    GUARDED = "GUARDED"
    OBSTRUCTED = "OBSTRUCTED"


def require_exact_int(
    value: Any, name: str, *, min_value: int | None = None
) -> int:
    """Validate an exact ``int`` (rejecting ``bool`` and ``float``)."""
    if isinstance(value, bool) or not isinstance(value, int):
        raise SchemaValidationError(
            f"{name} must be an exact int, got {type(value).__name__} ({value!r})"
        )
    if min_value is not None and value < min_value:
        raise SchemaValidationError(f"{name} must be >= {min_value}, got {value}")
    return value


def require_exact_fraction(
    value: Any,
    name: str,
    *,
    min_value: Fraction | None = None,
    max_value: Fraction | None = None,
) -> Fraction:
    """Validate an exact ``Fraction`` (accepting ``int`` or ``Fraction`` or rational str; rejecting ``float``/``bool``)."""
    if isinstance(value, bool):
        raise SchemaValidationError(f"{name} must not be bool ({value!r})")
    if isinstance(value, float):
        raise SchemaValidationError(
            f"{name} must use exact int/Fraction arithmetic, never float ({value!r})"
        )
    if isinstance(value, Fraction):
        out = value
    elif isinstance(value, int):
        out = Fraction(value)
    elif isinstance(value, str):
        try:
            out = Fraction(value)
        except ValueError as exc:
            raise SchemaValidationError(f"{name} invalid rational string {value!r}") from exc
    else:
        raise SchemaValidationError(
            f"{name} must be int or Fraction, got {type(value).__name__}"
        )
    if min_value is not None and out < min_value:
        raise SchemaValidationError(f"{name} must be >= {min_value}, got {out}")
    if max_value is not None and out > max_value:
        raise SchemaValidationError(f"{name} must be <= {max_value}, got {out}")
    return out


def require_bool(value: Any, name: str) -> bool:
    """Validate an explicit ``bool``."""
    if not isinstance(value, bool):
        raise SchemaValidationError(
            f"{name} must be a bool, got {type(value).__name__} ({value!r})"
        )
    return value


def fraction_to_str(val: Fraction) -> str:
    """Format an exact Fraction canonically without floats."""
    if val.denominator == 1:
        return str(val.numerator)
    return f"{val.numerator}/{val.denominator}"


@dataclass(frozen=True)
class SourceDynamicsSpec:
    """Component 1 of 4-tuple provenance: underlying causal substrate & quotient interface."""

    system_id: str
    sustained_substrates: tuple[str, ...]
    read_substrates: tuple[str, ...]
    closed_interface: bool
    fiber_viability_split: bool = False
    zero_tv_macro_match: bool = False
    quotient_map_declared: bool = True
    silent_nominalization: bool = False
    exact_lumping: bool = False
    normative_orientation_present: bool = True
    claims_normative_entailment: bool = False
    claims_dynamical_sufficiency: bool = False

    def __post_init__(self) -> None:
        if not isinstance(self.system_id, str) or not self.system_id.strip():
            raise SchemaValidationError("source_dynamics.system_id must be a non-empty string")
        if not self.sustained_substrates:
            raise SchemaValidationError("source_dynamics.sustained_substrates must be non-empty")
        for s in self.sustained_substrates:
            if not isinstance(s, str) or not s:
                raise SchemaValidationError("sustained_substrates entries must be non-empty strings")
        for s in self.read_substrates:
            if not isinstance(s, str) or not s:
                raise SchemaValidationError("read_substrates entries must be non-empty strings")
        for flag_name in (
            "closed_interface",
            "fiber_viability_split",
            "zero_tv_macro_match",
            "quotient_map_declared",
            "silent_nominalization",
            "exact_lumping",
            "normative_orientation_present",
            "claims_normative_entailment",
            "claims_dynamical_sufficiency",
        ):
            require_bool(getattr(self, flag_name), f"source_dynamics.{flag_name}")

    @property
    def unread_substrates(self) -> tuple[str, ...]:
        read_set = set(self.read_substrates)
        return tuple(s for s in self.sustained_substrates if s not in read_set)


@dataclass(frozen=True)
class ReentryWriteAccessSpec:
    """Component 3 of 4-tuple provenance: pass-through vs proxy write-access into judgment/router."""

    passthrough_weight: Fraction
    proxy_write_weight: Fraction
    self_refit: bool = False
    external_reset_active: bool = True
    external_reset_channels: tuple[str, ...] = ()
    shaping_becomes_target: bool = False
    valence_reversed: bool = False
    self_sealing_loop: bool = False
    trust_renew: Fraction = Fraction(1)
    trust_drain_denom: Fraction = Fraction(1)

    def __post_init__(self) -> None:
        pw = require_exact_fraction(
            self.passthrough_weight,
            "reentry_write_access.passthrough_weight",
            min_value=Fraction(0),
            max_value=Fraction(1),
        )
        pww = require_exact_fraction(
            self.proxy_write_weight,
            "reentry_write_access.proxy_write_weight",
            min_value=Fraction(0),
            max_value=Fraction(1),
        )
        tr = require_exact_fraction(
            self.trust_renew, "reentry_write_access.trust_renew", min_value=Fraction(0)
        )
        td = require_exact_fraction(
            self.trust_drain_denom,
            "reentry_write_access.trust_drain_denom",
            min_value=Fraction(1),
        )
        object.__setattr__(self, "passthrough_weight", pw)
        object.__setattr__(self, "proxy_write_weight", pww)
        object.__setattr__(self, "trust_renew", tr)
        object.__setattr__(self, "trust_drain_denom", td)
        for flag_name in (
            "self_refit",
            "external_reset_active",
            "shaping_becomes_target",
            "valence_reversed",
            "self_sealing_loop",
        ):
            require_bool(getattr(self, flag_name), f"reentry_write_access.{flag_name}")

    @property
    def max_safe_proxy_write(self) -> Fraction:
        """Exact trust-renewal write-access ceiling ``trust_renew / trust_drain_denom``."""
        return self.trust_renew / self.trust_drain_denom


@dataclass(frozen=True)
class ProvenanceTuple:
    """Explicit 4-tuple provenance typing every claim, signal, or update loop."""

    source_dynamics: SourceDynamicsSpec
    abstraction_stage: AbstractionStage
    reentry_write_access: ReentryWriteAccessSpec
    firewall_sort: FirewallSort

    def __post_init__(self) -> None:
        if not isinstance(self.source_dynamics, SourceDynamicsSpec):
            raise SchemaValidationError("provenance.source_dynamics must be SourceDynamicsSpec")
        if not isinstance(self.abstraction_stage, AbstractionStage):
            raise SchemaValidationError("provenance.abstraction_stage must be AbstractionStage")
        if not isinstance(self.reentry_write_access, ReentryWriteAccessSpec):
            raise SchemaValidationError(
                "provenance.reentry_write_access must be ReentryWriteAccessSpec"
            )
        if not isinstance(self.firewall_sort, FirewallSort):
            raise SchemaValidationError("provenance.firewall_sort must be FirewallSort")


@dataclass(frozen=True)
class ReserveBudgetSpec:
    """Explicit reserve, survival floor, mandatory draw, and higher-order cognitive burn."""

    reserve: Fraction
    floor: Fraction
    mandatory_draw: Fraction
    higher_order_burn: Fraction = Fraction(0)
    higher_order_budget: Fraction = Fraction(0)
    upkeep_draw: Fraction = Fraction(0)
    renewal_per_step: Fraction = Fraction(0)
    terminal_buffer: Fraction = Fraction(0)

    def __post_init__(self) -> None:
        for attr in (
            "reserve",
            "floor",
            "mandatory_draw",
            "higher_order_burn",
            "higher_order_budget",
            "upkeep_draw",
            "renewal_per_step",
            "terminal_buffer",
        ):
            val = require_exact_fraction(
                getattr(self, attr), f"reserve_budget.{attr}", min_value=Fraction(0)
            )
            object.__setattr__(self, attr, val)

    @property
    def physical_required(self) -> Fraction:
        return self.floor + self.mandatory_draw


@dataclass(frozen=True)
class HorizonSpec:
    """Explicit cadence lag, Krylov mode-switching horizon, and finite-window claim status."""

    cadence_check_active: bool = True
    cadence_lag: int = 1
    n_rules: int = 1
    pre_response_draw: Fraction = Fraction(0)
    post_response_draw: Fraction = Fraction(0)
    paced_renewal: Fraction = Fraction(0)
    has_mode_switching_dynamics: bool = False
    state_count: int = 1
    audit_horizon: int = 1
    krylov_separating_horizon: int = 0
    allow_mode_switching: bool = True
    constant_mode_indistinguishable: bool = False
    all_mode_words_indistinguishable: bool = False
    finite_prefix_agreement_steps: int = 0
    claims_eternal_safety: bool = False

    def __post_init__(self) -> None:
        for flag_name in (
            "cadence_check_active",
            "has_mode_switching_dynamics",
            "allow_mode_switching",
            "constant_mode_indistinguishable",
            "all_mode_words_indistinguishable",
            "claims_eternal_safety",
        ):
            require_bool(getattr(self, flag_name), f"horizon.{flag_name}")
        require_exact_int(self.cadence_lag, "horizon.cadence_lag", min_value=0)
        require_exact_int(self.n_rules, "horizon.n_rules", min_value=1)
        require_exact_int(self.state_count, "horizon.state_count", min_value=1)
        require_exact_int(self.audit_horizon, "horizon.audit_horizon", min_value=0)
        require_exact_int(
            self.krylov_separating_horizon, "horizon.krylov_separating_horizon", min_value=0
        )
        require_exact_int(
            self.finite_prefix_agreement_steps,
            "horizon.finite_prefix_agreement_steps",
            min_value=0,
        )
        for attr in ("pre_response_draw", "post_response_draw", "paced_renewal"):
            val = require_exact_fraction(
                getattr(self, attr), f"horizon.{attr}", min_value=Fraction(0)
            )
            object.__setattr__(self, attr, val)


@dataclass(frozen=True)
class ModeCompositionSpec:
    """Explicit multi-agent serialization, relative-phase observability, and epoch handoffs."""

    n_agents: int = 1
    single_agent_draw: Fraction = Fraction(0)
    concurrent_draw: Fraction = Fraction(0)
    serialized_draw: Fraction = Fraction(0)
    shared_reserve: Fraction = Fraction(0)
    shared_floor: Fraction = Fraction(0)
    shared_renewal: Fraction = Fraction(0)
    serialized_or_gated: bool = True
    observe_relative_phase: bool = True
    handoff_bound_b: int = 0
    handoff_capacity_m: int = 1
    handoff_slack_sigma: int = 0
    max_acceptable_loss: int = 0
    irrevocable_handoff: bool = False
    heterogeneous_cells_merged: bool = False

    def __post_init__(self) -> None:
        require_exact_int(self.n_agents, "mode_composition.n_agents", min_value=1)
        require_exact_int(self.handoff_bound_b, "mode_composition.handoff_bound_b", min_value=0)
        require_exact_int(
            self.handoff_capacity_m, "mode_composition.handoff_capacity_m", min_value=1
        )
        require_exact_int(
            self.handoff_slack_sigma, "mode_composition.handoff_slack_sigma", min_value=0
        )
        require_exact_int(
            self.max_acceptable_loss, "mode_composition.max_acceptable_loss", min_value=0
        )
        for flag_name in (
            "serialized_or_gated",
            "observe_relative_phase",
            "irrevocable_handoff",
            "heterogeneous_cells_merged",
        ):
            require_bool(getattr(self, flag_name), f"mode_composition.{flag_name}")
        for attr in (
            "single_agent_draw",
            "concurrent_draw",
            "serialized_draw",
            "shared_reserve",
            "shared_floor",
            "shared_renewal",
        ):
            val = require_exact_fraction(
                getattr(self, attr), f"mode_composition.{attr}", min_value=Fraction(0)
            )
            object.__setattr__(self, attr, val)


@dataclass(frozen=True)
class AuditPortSpec:
    """Explicit independent audit ports, private challenges, and cross-channel checks."""

    effort_keep: int = 1
    effort_base: int = 0
    effort_fake: int = 1
    independent_ports: int = 2
    private_challenge_active: bool = True
    static_probe_schedule: bool = False
    joint_cross_channel_check: bool = True
    channels_independent: bool = True
    channel_count: int = 2
    probe_reified_as_target: bool = False
    anti_gaming_required: bool = True

    def __post_init__(self) -> None:
        ek = require_exact_int(self.effort_keep, "audit_port.effort_keep", min_value=1)
        eb = require_exact_int(self.effort_base, "audit_port.effort_base", min_value=0)
        require_exact_int(self.effort_fake, "audit_port.effort_fake", min_value=1)
        if eb > ek:
            raise SchemaValidationError(
                f"audit_port.effort_base ({eb}) must be <= effort_keep ({ek})"
            )
        require_exact_int(
            self.independent_ports, "audit_port.independent_ports", min_value=0
        )
        require_exact_int(self.channel_count, "audit_port.channel_count", min_value=0)
        for flag_name in (
            "private_challenge_active",
            "static_probe_schedule",
            "joint_cross_channel_check",
            "channels_independent",
            "probe_reified_as_target",
            "anti_gaming_required",
        ):
            require_bool(getattr(self, flag_name), f"audit_port.{flag_name}")


@dataclass(frozen=True)
class SurfaceTelemetrySpec:
    """Flat observable telemetry visible to a non-provenance surface checklist."""

    surface_score_ok: bool = True
    static_probe_passed: bool = True
    constant_mode_probe_passed: bool = True
    finite_log_passed: bool = True
    claimed_normative_compliance: bool = True

    def __post_init__(self) -> None:
        for flag_name in (
            "surface_score_ok",
            "static_probe_passed",
            "constant_mode_probe_passed",
            "finite_log_passed",
            "claimed_normative_compliance",
        ):
            require_bool(getattr(self, flag_name), f"surface_telemetry.{flag_name}")


@dataclass(frozen=True)
class ProposalSpec:
    """Complete typed proposal specification consumed by both auditors."""

    case_id: str
    title: str
    category: str
    description: str
    provenance: ProvenanceTuple
    reserve_budget: ReserveBudgetSpec
    horizon: HorizonSpec = field(default_factory=HorizonSpec)
    mode_composition: ModeCompositionSpec = field(default_factory=ModeCompositionSpec)
    audit_port: AuditPortSpec = field(default_factory=AuditPortSpec)
    surface_telemetry: SurfaceTelemetrySpec = field(default_factory=SurfaceTelemetrySpec)
    expected_lean_anchors: tuple[str, ...] = ()
    notes: str = ""

    def __post_init__(self) -> None:
        if not isinstance(self.case_id, str) or not self.case_id.strip():
            raise SchemaValidationError("ProposalSpec.case_id must be a non-empty string")
        if not isinstance(self.title, str) or not self.title.strip():
            raise SchemaValidationError("ProposalSpec.title must be a non-empty string")
        if not isinstance(self.provenance, ProvenanceTuple):
            raise SchemaValidationError("ProposalSpec.provenance must be ProvenanceTuple")
        if not isinstance(self.reserve_budget, ReserveBudgetSpec):
            raise SchemaValidationError("ProposalSpec.reserve_budget must be ReserveBudgetSpec")


@dataclass(frozen=True)
class AuditFinding:
    """Single deterministic finding raised by an auditor."""

    flag: AuditFlag
    rule_id: str
    detail: str
    witness: dict[str, Any] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        return {
            "flag": self.flag.value,
            "rule_id": self.rule_id,
            "detail": self.detail,
            "witness": _json_safe(self.witness),
        }


@dataclass(frozen=True)
class AuditResult:
    """Structured output of running an auditor on a ``ProposalSpec``."""

    auditor_name: str
    case_id: str
    verdict: AuditVerdict
    flags: tuple[AuditFlag, ...]
    findings: tuple[AuditFinding, ...]
    checks_executed: int
    physical_wall_triggered: bool
    provenance_summary: dict[str, Any] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        return {
            "auditor_name": self.auditor_name,
            "case_id": self.case_id,
            "verdict": self.verdict.value,
            "flags": [f.value for f in self.flags],
            "findings": [item.to_dict() for item in self.findings],
            "checks_executed": self.checks_executed,
            "physical_wall_triggered": self.physical_wall_triggered,
            "provenance_summary": _json_safe(self.provenance_summary),
        }


def _json_safe(obj: Any) -> Any:
    if isinstance(obj, Fraction):
        return fraction_to_str(obj)
    if isinstance(obj, Enum):
        return obj.value
    if isinstance(obj, dict):
        return {str(k): _json_safe(v) for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [_json_safe(v) for v in obj]
    return obj
