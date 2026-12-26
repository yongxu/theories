"""Independent second-kernel Lean proof checker & statement review verifier."""

from __future__ import annotations

import subprocess

from ._tools import *  # noqa: F401,F403
from ._tools import (
    _lean_code_lines,
    _lean_declaration_start,
    _lean_header_end,
    _DECL_HEADER_RE,
    _DETERMINISTIC_REPLAY_EVIDENCE_RE,
    _DUAL_KERNEL_HINT_KINDS,
    _FORMAL_LEAN_THEOREM_CLAIM_RE,
    _HARD_TAMPER_OR_REFUTE_CODES,
    _LEAN_BLOCK_TOKEN_RE,
    _LEAN_BUILD_EVIDENCE_RE,
    _LEAN_HEADER_TOKEN_RE,
    _LEAN_MASK_TOKEN_RE,
    _LEAN_NAME,
    _LEAN_SCOPE_RE,
    _MODULE_NAME_RE,
    _NANODA_SKIPPED_RE,
    _NANODA_SUCCESS_RE,
    _NON_THEOREM_LEAN_REF_RE,
    _NON_THEOREM_REPLAY_HINT_KINDS,
    _NON_THEOREM_WASM_REF_RE,
    _PLACEHOLDER_REVIEWERS,
    _PLACEHOLDER_REVIEW_MEDIUMS,
    _SHA256_HEX_RE,
    _SINGLE_KERNEL_HINT_KINDS,
    _WALL_BIT_NAMES,
    _canonical_receipt_payload,
    _check_current_build,
    _current_tree_inputs,
    _is_executable_file,
    _is_sha256_hex,
    _is_strict_int,
    _list_module_declarations,
    _module_source_rel,
    _probe_nanoda_version,
    _resolve_formal_dir,
    _resolve_repo_root,
    _validate_permitted_axioms,
)
from ._runner import *  # noqa: F401,F403
from ._runner import (
    _extract_structured_receipt,
    _sanitize_checker_arg,
    _sanitize_non_theorem_lean_refs,
    _target_matches,
)
from ._statement_review import *  # noqa: F401,F403
from ._statement_review import (
    _claim_asserts_formal_lean_theorem,
    _flatten_evidence_text,
    _reconcile_base_audit,
    _sanitize_non_theorem_wasm_refs,
)
