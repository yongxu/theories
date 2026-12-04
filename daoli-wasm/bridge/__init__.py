"""Phase 4 WASM entry points for a Python CLI."""

from .frontdoor import (
    FrontDoorError,
    audit_and_expose_hidden_premises,
    build_widening_prompt,
    parse_claim_clauses,
    parse_claim_to_envelope,
    parse_expr,
    rat_from_fraction,
)
from .online_monitor import (
    OnlineTrajectoryMonitor,
    load_json_exact,
    run_landed_fb4_rlhf_heldout,
    run_landed_fb4_ville_trace,
)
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
    "FrontDoorError",
    "OnlineTrajectoryMonitor",
    "audit_and_expose_hidden_premises",
    "build_widening_prompt",
    "check_tri_surface",
    "compile_wen",
    "export_dcert_lean4",
    "load_json_exact",
    "parse_claim_clauses",
    "parse_claim_to_envelope",
    "parse_expr",
    "rat_from_fraction",
    "run_fb4_monitor",
    "run_landed_fb4_rlhf_heldout",
    "run_landed_fb4_ville_trace",
    "run_prc1_envelope",
    "run_prc3_audit",
    "verify_dcert",
]
