"""Thin WASM facade delegating PRC process replay to `daoli-core-wasm` op 7."""

from __future__ import annotations

from typing import Any

from . import prc_ir as ir
from .prc_ir import PrcBundle
from .target_b import (
    ARCH_PROOF_MAP,
    _UNSET,
    _check_bundle_certification_tamper,
    _find_forged_certification,
    evaluate_target_c_monitor,
)
from .trajectory_audit import ANTI_GREEN_LIGHT_CERTIFICATION
from .wasm_dispatch import run_prc_step_semantics_via_wasm


def execute_run_step_semantics(bundle: PrcBundle, *, steps: int | None = None) -> dict[str, Any]:
    """Replay the specified action trajectory via `daoli-core-wasm` op 7."""
    forged = _check_bundle_certification_tamper(bundle)
    if forged is not _UNSET:
        return {
            "verdict": ir.TAMPER_FORGED_CERTIFICATION,
            "exit_code": ir.verdict_exit_code(ir.TAMPER_FORGED_CERTIFICATION),
            "reason": f"Forged overall_certification {forged!r}; must be {ANTI_GREEN_LIGHT_CERTIFICATION!r}",
            "overall_certification": ANTI_GREEN_LIGHT_CERTIFICATION,
        }
    checked = ir.compile_check_bundle(bundle)
    if not checked.ok:
        return {**checked.to_dict(), "overall_certification": ANTI_GREEN_LIGHT_CERTIFICATION}
    raw_bundle = {**bundle.raw, "query": bundle.query}
    return run_prc_step_semantics_via_wasm(raw_bundle, steps=steps)
