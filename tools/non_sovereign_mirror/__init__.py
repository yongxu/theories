"""Non-Sovereign Mirror (一体之器 · 无执宰互镜).

A calm, local-first, zero-dependency human-AI structural reflection tool.
"""

from .mirror_core import (
    BUILTIN_SCENARIOS,
    CERTIFICATION_FIREWALL,
    NORMATIVE_FIREWALL,
    VALID_MODES,
    VALID_PROVIDERS,
    AuditLogEntry,
    ClaimClassification,
    ClosureSignal,
    MirrorReflection,
    OmissionItem,
    ProviderConfigError,
    Scenario,
    SevenDayReport,
    analyze_exchange,
    append_audit_log,
    compute_seven_day_report,
    format_reflection_text,
    get_scenario,
    reflect_with_provider,
)

__all__ = [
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
    "VALID_MODES",
    "VALID_PROVIDERS",
    "analyze_exchange",
    "append_audit_log",
    "compute_seven_day_report",
    "format_reflection_text",
    "get_scenario",
    "reflect_with_provider",
]
