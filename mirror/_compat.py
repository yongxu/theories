"""Backward-compatible module alias finder for reorganized `mirror` subpackages.

Allows external scripts, frozen runners, and `python3 -m mirror.<mod>` invocations
to resolve legacy flat module paths (e.g. `mirror.action_boundary_gate`,
`mirror.reversible_undo_verifier`, `mirror.second_checker`) directly to their
canonical subpackage modules without duplicating shim files at `mirror/` root.

Pure Python 3.11+ standard library only. Zero floats. Zero bare assert statements.
"""

from __future__ import annotations

import importlib
from importlib.abc import Loader, MetaPathFinder
from importlib.machinery import ModuleSpec
import importlib.util
import sys
from types import ModuleType
from typing import Any, Sequence

COMPAT_MODULE_ALIASES: dict[str, str] = {
    # Guards
    "action_boundary_gate": "mirror.guards.action_boundary_gate",
    "command_text": "mirror.guards.command_text",
    "reversible_undo_verifier": "mirror.guards.reversible_undo_verifier",
    "collab_lighthouse": "mirror.guards.collab_lighthouse",
    "meta_revision_guard": "mirror.guards.meta_revision_guard",
    "attention_aggregation": "mirror.guards.attention_aggregation",
    "projection_audit": "mirror.guards.projection_audit",
    "coordination_guard": "mirror.guards.coordination_guard",
    "git_decision_audit": "mirror.guards.git_decision_audit",
    "real_trace_audit": "mirror.guards.real_trace_audit",
    "structured_extractors": "mirror.guards.structured_extractors",
    # Verifiers
    "claim_check": "mirror.verifiers.claim_check",
    "evidence_packet": "mirror.verifiers.evidence_packet",
    "freeze_locks": "mirror.verifiers.freeze_locks",
    "receipt_adapters": "mirror.verifiers.receipt_adapters",
    "second_checker": "mirror.verifiers.second_checker",
    "empirical_status": "mirror.verifiers.empirical_status",
    "empirical_receipt_verifier": "mirror.verifiers.empirical_receipt_verifier",
    "machine_check_log": "mirror.verifiers.machine_check_log",
    "lean_obligations": "mirror.verifiers.lean_obligations",
    "gov_exec_wasm_runtime": "mirror.verifiers.gov_exec_wasm_runtime",
    # Calculators
    "reading": "mirror.calculators.reading",
    "response": "mirror.calculators.response",
    "choice": "mirror.calculators.choice",
    "choice_examples": "mirror.calculators.choice_examples",
    "replies": "mirror.calculators.replies",
    "inquiry": "mirror.calculators.inquiry",
    "renewal": "mirror.calculators.renewal",
    "calibration": "mirror.calculators.calibration",
    "lineage": "mirror.calculators.lineage",
    "local_return": "mirror.calculators.local_return",
    "information": "mirror.calculators.information",
    "hypergraph_cut": "mirror.calculators.hypergraph_cut",
    "prw_phi": "mirror.calculators.prw_phi",
    # Thermometers & situation loop
    "shengsheng_thermometer": "mirror.thermometer.shengsheng",
    "_shengsheng_common": "mirror.thermometer._shengsheng_common",
    "_shengsheng_compat": "mirror.thermometer._shengsheng_compat",
    "_shengsheng_stopping": "mirror.thermometer._shengsheng_stopping",
    "_shengsheng_vortex": "mirror.thermometer._shengsheng_vortex",
    "loop_tracker": "mirror.thermometer.loop_tracker",
    "situation_loop": "mirror.thermometer.situation_loop",
    "situation_proposer": "mirror.thermometer.situation_proposer",
    # Wen bridges & workbench
    "wen4_bridge": "mirror.wen.wen4_bridge",
    "m2_refresher": "mirror.wen.m2_refresher",
    "m3_proposer": "mirror.wen.m3_proposer",
    "wen_workbench": "mirror.wen.workbench",
    "wen_workbench_m3": "mirror.wen.workbench_m3",
    # Legacy / withdrawn / frozen Tier-3 modules
    "boundary_gate": "mirror.legacy.boundary_gate",
    "action_gate": "mirror.legacy.action_gate",
    "semantic_review": "mirror.legacy.semantic_review",
    "wen_sitop_bridge": "mirror.legacy.wen_sitop_bridge",
    "mirror_core": "mirror.legacy.mirror_core",
    "detectors": "mirror.legacy.detectors",
    "_detector_clauses": "mirror.legacy._detector_clauses",
    "_detector_scenarios": "mirror.legacy._detector_scenarios",
    "_detector_wenli": "mirror.legacy._detector_wenli",
    "sketch_bridge": "mirror.legacy.sketch_bridge",
    "span_verifier": "mirror.legacy.span_verifier",
}


def resolve_alias_target(fullname: str) -> str | None:
    """Map `mirror.<legacy_mod>[.<submod>...]` to its canonical dotted name."""
    if not fullname.startswith("mirror."):
        return None
    rest = fullname[len("mirror.") :]
    head, sep, tail = rest.partition(".")
    canonical = COMPAT_MODULE_ALIASES.get(head)
    if canonical is None:
        return None
    return f"{canonical}.{tail}" if sep else canonical


class _MirrorCompatLoader(Loader):
    """Loader that aliases `mirror.<old>` directly to the canonical module object."""

    def __init__(self, target_name: str, target_spec: ModuleSpec) -> None:
        self._target_name = target_name
        self._target_spec = target_spec

    def create_module(self, spec: ModuleSpec) -> ModuleType:
        target_mod = importlib.import_module(self._target_name)
        sys.modules[spec.name] = target_mod
        if spec.name.count(".") == 1:
            parent = sys.modules.get("mirror")
            if parent is not None:
                setattr(parent, spec.name.split(".", 1)[1], target_mod)
        return target_mod

    def exec_module(self, module: ModuleType) -> None:
        module.__spec__ = self._target_spec
        return None

    def get_code(self, fullname: str) -> Any:
        loader = self._target_spec.loader
        if loader is not None and hasattr(loader, "get_code"):
            return loader.get_code(self._target_name)
        return None

    def get_source(self, fullname: str) -> str | None:
        loader = self._target_spec.loader
        if loader is not None and hasattr(loader, "get_source"):
            return loader.get_source(self._target_name)
        return None


class _MirrorCompatFinder(MetaPathFinder):
    """MetaPathFinder resolving legacy flat `mirror.<mod>` names."""

    def find_spec(
        self,
        fullname: str,
        path: Sequence[str] | None = None,
        target: ModuleType | None = None,
    ) -> ModuleSpec | None:
        del path, target
        canonical = resolve_alias_target(fullname)
        if canonical is None:
            return None
        target_spec = importlib.util.find_spec(canonical)
        if target_spec is None:
            return None
        is_pkg = target_spec.submodule_search_locations is not None
        loader = _MirrorCompatLoader(canonical, target_spec)
        spec = ModuleSpec(
            name=fullname,
            loader=loader,
            origin=target_spec.origin,
            is_package=is_pkg,
        )
        if is_pkg and target_spec.submodule_search_locations is not None:
            spec.submodule_search_locations = list(target_spec.submodule_search_locations)
        return spec


_FINDER_INSTANCE: _MirrorCompatFinder | None = None


def install_compat_finder() -> None:
    """Install the backward-compatible alias finder onto `sys.meta_path` once."""
    global _FINDER_INSTANCE
    if _FINDER_INSTANCE is not None and _FINDER_INSTANCE in sys.meta_path:
        return
    _FINDER_INSTANCE = _MirrorCompatFinder()
    sys.meta_path.append(_FINDER_INSTANCE)


__all__ = [
    "COMPAT_MODULE_ALIASES",
    "install_compat_finder",
    "resolve_alias_target",
]
