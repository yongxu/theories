#!/usr/bin/env python3
"""Thin compatibility shim for the promoted top-level `daoli` package (`RS-B1`).

Preserves `python3 -B tools/daoli.py ...` and all subcommands (`check`, `diagnose`,
`colearning`, `ir`, `unify`, `contract`, `refute`, `run`, `monitor`, `compile`,
`parse`, `roundtrip`, `audit-trajectory`, `audit-demo`, `audit-real`, `audit-llm`).
"""
from __future__ import annotations

import sys
from pathlib import Path

REPO_ROOT: Path = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from daoli.daoli_cli import (  # noqa: E402, F401
    AUDIT_SUBCOMMANDS,
    RUNTIME_DIR,
    _all_colearning_preset_reports,
    _format_colearning_item,
    _format_diag_item,
    _format_pipeline_item,
    _handle_check,
    _handle_colearning,
    _handle_diagnose,
    _load_script_module,
    _run_contract,
    _run_ir,
    _verify_colearning_reports_anchors,
    _write_or_print,
    build_parser,
    main,
)

if __name__ == "__main__":
    raise SystemExit(main())
