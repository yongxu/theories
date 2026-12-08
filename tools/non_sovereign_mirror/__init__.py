"""Open Mirror (一体之器 · 敞镜) — relational structural reflection engine.

A calm, local-first, zero-dependency human-AI structural reflection tool.
Note: `tools.non_sovereign_mirror` is retained as a backwards-compatible module
path alongside the canonical `tools.open_mirror` entry point.
"""

from .mirror_core import (
    BUILTIN_SCENARIOS,
    CERTIFICATION_FIREWALL,
    NORMATIVE_FIREWALL,
    VALID_ACTION_VERDICTS,
    VALID_MODES,
    VALID_PROVENANCE_CHANNELS,
    VALID_PROVIDERS,
    ActionCheckResult,
    AuditLogEntry,
    ClaimClassification,
    ClosureSignal,
    MirrorReflection,
    OmissionItem,
    ProviderConfigError,
    Scenario,
    SevenDayReport,
    WenMirrorFrame,
    analyze_exchange,
    append_audit_log,
    append_feedback_log,
    check_action,
    compute_seven_day_report,
    format_compact_card,
    format_reflection_text,
    get_scenario,
    reflect_with_provider,
)

__all__ = [
    "ActionCheckResult",
    "AuditLogEntry",
    "BUILTIN_SCENARIOS",
    "CERTIFICATION_FIREWALL",
    "ClaimClassification",
    "ClosureSignal",
    "MirrorReflection",
    "NORMATIVE_FIREWALL",
    "OmissionItem",
    "ProviderConfigError",
    "Scenario",
    "SevenDayReport",
    "VALID_ACTION_VERDICTS",
    "VALID_MODES",
    "VALID_PROVENANCE_CHANNELS",
    "VALID_PROVIDERS",
    "WenMirrorFrame",
    "analyze_exchange",
    "append_audit_log",
    "append_feedback_log",
    "check_action",
    "compute_seven_day_report",
    "format_compact_card",
    "format_reflection_text",
    "get_scenario",
    "reflect_with_provider",
]
