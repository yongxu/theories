"""Phase 4 WASM entry points for a Python CLI."""

from .wasm_backend import (
    check_tri_surface,
    compile_wen,
    export_dcert_lean4,
    run_fb4_monitor,
    run_prc1_envelope,
    run_prc3_audit,
    verify_dcert,
)

__all__ = [
    "check_tri_surface", "compile_wen", "export_dcert_lean4", "run_fb4_monitor",
    "run_prc1_envelope", "run_prc3_audit", "verify_dcert",
]
