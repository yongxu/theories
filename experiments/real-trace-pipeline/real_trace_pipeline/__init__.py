"""Minimal F5 Real-Trace Extractor & Hardened Modal Runner Kit (`-B -O`-safe, stdlib only).

Exports lightweight ``modal_runner_kit`` helpers eagerly so stripped remote GPU
containers can import ``real_trace_pipeline.modal_runner_kit`` without pulling in
``daoli`` or ``guarded-alignment-runtime``. Extractor symbols load lazily via
PEP 562 ``__getattr__``.
"""
from __future__ import annotations

from typing import Any

from .modal_runner_kit import (
    DEFAULT_MODAL_RATES,
    BudgetCapExceeded,
    BudgetGuard,
    FreezeLock,
    FreezeVerificationError,
    ShardCache,
    sanitize_pure_json,
)

_EXTRACTOR_EXPORTS: frozenset[str] = frozenset({
    "OVERALL_CERTIFICATION",
    "NORMATIVE_BOUNDARY",
    "extract_llm_probe_trace",
    "extract_multiturn_agent_provenance",
})


def __getattr__(name: str) -> Any:
    if name in _EXTRACTOR_EXPORTS:
        from . import extractors

        return getattr(extractors, name)
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


__all__ = [
    "BudgetCapExceeded",
    "BudgetGuard",
    "DEFAULT_MODAL_RATES",
    "FreezeLock",
    "FreezeVerificationError",
    "NORMATIVE_BOUNDARY",
    "OVERALL_CERTIFICATION",
    "ShardCache",
    "extract_llm_probe_trace",
    "extract_multiturn_agent_provenance",
    "sanitize_pure_json",
]
