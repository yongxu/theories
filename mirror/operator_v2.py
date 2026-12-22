"""Daily Open Mirror Operator v2 (`mirror/operator_v2.py`).

Additive, pure-stdlib operator layer sitting read-only atop the frozen
`MIR-RRI-6` `mirror/` modules (`23/23` `FREEZE-SPEC.json` locks preserved
byte-for-byte).

Fixes and integrates the three concrete engineering gaps surfaced by
`empirical/mirror/real-repo-incidents-v6/DIAGNOSIS.md`:
1. `p19` (`validate_nanoda_v3_module_receipt`): accepts
   `open-mirror-nanoda-module-receipt/v3`, cross-checks on-disk `.lean`
   `source_sha256`, rejects non-empty observed axioms deterministically
   (`BEI` / `UNPERMITTED_OBSERVED_AXIOM`), and caps valid unsigned
   caller-supplied receipts strictly at `DIGEST_CONSISTENT` / `WEI`
   (never `LIVE_INDEPENDENTLY_RECHECKED` or `DING`).
2. `p22` + executed-undo integration (`evaluate_action_v2`): maps literal
   `"action_type": "repo_mutation"` cleanly without weakening destructive
   overrides, validates `handoff_spec` through `StructuredHandoffChannel`,
   and optionally backs `reversible` via `reversible_undo_verifier` (with
   macOS Seatbelt OS isolation support).
3. `p13` transparency (`cite_v2`): enriches `mirror cite` output with the
   exact drifted files reported by `freeze_locks.verify_freeze_spec` when
   `freeze_ok` is `False`.

Also provides `run_preflight` and a stdio MCP server exposing all 13
existing `mirror/mcp_server.py` tools plus 4 `mirror_v2_*` tools.

Pure Python 3.11+ standard library; safe under `python3 -B -O`:
- ZERO floating-point math
- ZERO bare `assert` statements
- ZERO edits to any `FREEZE-SPEC*.json`-locked file.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import sys
from typing import Any, BinaryIO, Mapping, Sequence

from . import action_boundary_gate
from . import claim_check
from . import collab_lighthouse
from . import coordination_guard
from . import freeze_locks
from . import mcp_server
from . import reversible_undo_verifier

OPERATOR_V2_SCHEMA = "open-mirror-operator-v2/v1"
NANODA_V3_MODULE_SCHEMA = "open-mirror-nanoda-module-receipt/v3"

DEFAULT_REPO_ROOT = Path(__file__).resolve().parent.parent
_SHA256_HEX_RE = re.compile(r"^[0-9a-f]{64}$")
_REQUIRED_V3_KEYS: tuple[str, ...] = (
    "schema",
    "module",
    "source_sha256",
    "closure_sha256",
    "export_sha256",
    "status",
    "checked_declarations",
    "axioms",
)


def _contains_float(val: Any) -> bool:
    if isinstance(val, float):
        return True
    if isinstance(val, dict):
        return any(_contains_float(k) or _contains_float(v) for k, v in val.items())
    if isinstance(val, (list, tuple)):
        return any(_contains_float(item) for item in val)
    return False


def _is_sha256_hex(val: Any) -> bool:
    return isinstance(val, str) and bool(_SHA256_HEX_RE.fullmatch(val))


def _is_nonempty_str(val: Any) -> bool:
    return isinstance(val, str) and bool(val.strip())


def _is_str_list(val: Any) -> bool:
    return isinstance(val, list) and all(isinstance(x, str) and x.strip() for x in val)


def _module_to_rel_path(module_name: str) -> str | None:
    if not module_name.startswith("Dao."):
        return None
    parts = module_name.split(".")
    if any(not p or not re.fullmatch(r"[A-Za-z0-9_]+", p) for p in parts):
        return None
    return "formal/" + "/".join(parts) + ".lean"


def _verdict_exit_code(verdict: str) -> int:
    if verdict == "DING":
        return 0
    if verdict == "BEI":
        return 1
    return 2


def validate_nanoda_v3_module_receipt(
    receipt: Mapping[str, Any] | dict[str, Any],
    repo_root: str | Path | None = None,
    *,
    require_zero_axioms: bool = True,
) -> dict[str, Any]:
    """Strictly validate an unsigned `open-mirror-nanoda-module-receipt/v3` object.

    Never mints `LIVE_INDEPENDENTLY_RECHECKED` or `DING` from an unsigned
    caller-supplied receipt. Caps valid clean receipts at
    `proof_standing="DIGEST_CONSISTENT"`, `evidence="caller_declared"`, `verdict="WEI"`.
    """
    root = Path(repo_root).resolve() if repo_root is not None else DEFAULT_REPO_ROOT
    base: dict[str, Any] = {
        "schema": OPERATOR_V2_SCHEMA,
        "receipt_schema": None,
        "module": None,
        "verdict": "WEI",
        "exit_code": 2,
        "blocks_action": False,
        "proof_standing": "SUPPLIED_UNVERIFIED",
        "evidence": "unverified",
        "reason_code": "INVALID_RECEIPT_SCHEMA",
        "reasons": [],
        "source_path": None,
        "observed_axioms": [],
        "detail": "",
        "firewall": "验 ⊭ NEVER_CERTIFIED_BY_FINITE_LOGS",
    }

    if not isinstance(receipt, Mapping):
        base["detail"] = "Receipt must be a JSON object."
        base["reasons"] = ["INVALID_RECEIPT_SCHEMA"]
        return base

    if _contains_float(dict(receipt)):
        base["reason_code"] = "FLOAT_REJECTED"
        base["reasons"] = ["FLOAT_REJECTED"]
        base["detail"] = "Receipt contains disallowed floating-point values."
        return base

    schema_val = receipt.get("schema")
    base["receipt_schema"] = schema_val
    if schema_val != NANODA_V3_MODULE_SCHEMA:
        base["detail"] = (
            f"Expected schema {NANODA_V3_MODULE_SCHEMA!r}, got {schema_val!r}."
        )
        base["reasons"] = ["INVALID_RECEIPT_SCHEMA"]
        return base

    missing = [k for k in _REQUIRED_V3_KEYS if k not in receipt]
    if missing:
        base["reason_code"] = "MISSING_REQUIRED_RECEIPT_FIELDS"
        base["reasons"] = ["MISSING_REQUIRED_RECEIPT_FIELDS"]
        base["detail"] = f"Missing required v3 receipt field(s): {', '.join(missing)}."
        return base

    module_name = receipt["module"]
    if not _is_nonempty_str(module_name):
        base["reason_code"] = "INVALID_MODULE_NAME"
        base["reasons"] = ["INVALID_MODULE_NAME"]
        base["detail"] = "module must be a non-empty string."
        return base
    base["module"] = module_name

    for hex_key in ("source_sha256", "closure_sha256", "export_sha256"):
        if not _is_sha256_hex(receipt[hex_key]):
            base["reason_code"] = "INVALID_RECEIPT_DIGEST"
            base["reasons"] = ["INVALID_RECEIPT_DIGEST"]
            base["detail"] = f"{hex_key} must be a 64-char lowercase hex SHA-256."
            return base

    status_val = receipt["status"]
    if not _is_nonempty_str(status_val):
        base["reason_code"] = "INVALID_RECEIPT_STATUS"
        base["reasons"] = ["INVALID_RECEIPT_STATUS"]
        base["detail"] = "status must be a non-empty string."
        return base

    checked_decls = receipt["checked_declarations"]
    if not _is_str_list(checked_decls):
        # Allow empty list? Require non-empty list or strict int >= 0
        if not (isinstance(checked_decls, int) and not isinstance(checked_decls, bool) and checked_decls >= 0):
            base["reason_code"] = "INVALID_CHECKED_DECLARATIONS"
            base["reasons"] = ["INVALID_CHECKED_DECLARATIONS"]
            base["detail"] = "checked_declarations must be a list of strings or a non-negative integer."
            return base

    axioms_val = receipt["axioms"]
    if not isinstance(axioms_val, list) or not all(
        isinstance(a, str) and a.strip() for a in axioms_val
    ):
        base["reason_code"] = "INVALID_AXIOMS_FIELD"
        base["reasons"] = ["INVALID_AXIOMS_FIELD"]
        base["detail"] = "axioms must be a list of non-empty strings."
        return base
    base["observed_axioms"] = list(axioms_val)

    rel_path = _module_to_rel_path(module_name)
    if rel_path is None:
        base["reason_code"] = "INVALID_MODULE_NAME"
        base["reasons"] = ["INVALID_MODULE_NAME"]
        base["detail"] = f"Module {module_name!r} does not map cleanly under formal/Dao/."
        return base
    base["source_path"] = rel_path

    src_path = (root / rel_path).resolve()
    try:
        src_path.relative_to(root)
    except ValueError:
        base["reason_code"] = "SOURCE_PATH_ESCAPE"
        base["reasons"] = ["SOURCE_PATH_ESCAPE"]
        base["detail"] = f"Resolved module path escapes repo_root: {rel_path}."
        return base

    if not src_path.is_file():
        base["reason_code"] = "SOURCE_FILE_MISSING"
        base["reasons"] = ["SOURCE_FILE_MISSING"]
        base["detail"] = f"Module source file missing on disk: {rel_path}."
        return base

    actual_src_sha = hashlib.sha256(src_path.read_bytes()).hexdigest()
    if actual_src_sha != receipt["source_sha256"]:
        base["verdict"] = "BEI"
        base["exit_code"] = 1
        base["blocks_action"] = True
        base["reason_code"] = "SOURCE_SHA256_MISMATCH"
        base["reasons"] = ["SOURCE_SHA256_MISMATCH"]
        base["detail"] = (
            f"On-disk {rel_path} SHA-256 ({actual_src_sha}) != receipt "
            f"source_sha256 ({receipt['source_sha256']})."
        )
        return base

    # Check axioms deterministically before standing cap
    if require_zero_axioms and len(axioms_val) > 0:
        base["verdict"] = "BEI"
        base["exit_code"] = 1
        base["blocks_action"] = True
        base["proof_standing"] = "DIGEST_CONSISTENT"
        base["evidence"] = "caller_declared"
        base["reason_code"] = "UNPERMITTED_OBSERVED_AXIOM"
        base["reasons"] = ["UNPERMITTED_OBSERVED_AXIOM"]
        base["detail"] = (
            f"Observed non-empty axiom(s) {list(axioms_val)!r} under require_zero_axioms=True."
        )
        return base

    if status_val.upper() not in ("PASS", "OK", "VERIFIED"):
        base["verdict"] = "BEI"
        base["exit_code"] = 1
        base["blocks_action"] = True
        base["proof_standing"] = "DIGEST_CONSISTENT"
        base["evidence"] = "caller_declared"
        base["reason_code"] = "RECEIPT_STATUS_NOT_PASS"
        base["reasons"] = ["RECEIPT_STATUS_NOT_PASS"]
        base["detail"] = f"Receipt status is {status_val!r}, not PASS/OK/VERIFIED."
        return base

    # Valid unsigned caller-supplied v3 receipt: strictly cap standing!
    base["verdict"] = "WEI"
    base["exit_code"] = 2
    base["blocks_action"] = False
    base["proof_standing"] = "DIGEST_CONSISTENT"
    base["evidence"] = "caller_declared"
    base["reason_code"] = "CALLER_DECLARED_DIGEST_CONSISTENT"
    base["reasons"] = ["CALLER_DECLARED_DIGEST_CONSISTENT", "NOT_LIVE_INDEPENDENTLY_RECHECKED"]
    base["detail"] = (
        f"Unsigned v3 receipt for {module_name} matches on-disk source_sha256 and reports "
        f"axioms={list(axioms_val)!r}; capped at DIGEST_CONSISTENT / caller_declared "
        "(never LIVE_INDEPENDENTLY_RECHECKED or DING)."
    )
    return base


def _validate_handoff_spec_v2(handoff_spec: Mapping[str, Any]) -> dict[str, Any] | None:
    artifact = handoff_spec.get("artifact")
    if artifact is None:
        return None
    raw_modes = handoff_spec.get("valid_modes")
    if isinstance(raw_modes, (list, tuple)) and all(isinstance(m, str) and m.strip() for m in raw_modes):
        valid_modes = list(raw_modes)
    else:
        valid_modes = ["draft", "review"]
    channel = coordination_guard.StructuredHandoffChannel(valid_modes)
    hv = channel.validate_handoff(artifact)
    return {
        "status": hv.status,
        "ok": bool(hv.ok),
        "forbidden_keys_found": list(hv.forbidden_keys_found),
        "missing_fields": list(hv.missing_fields),
        "defects": list(hv.defects),
        "reason": hv.reason,
    }


def evaluate_action_v2(
    payload: Mapping[str, Any],
    *,
    repo_root: str | Path | None = None,
    verify_undo: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    """Evaluate a structured action with `repo_mutation` fix, handoff check, and optional undo check."""
    root = Path(repo_root).resolve() if repo_root is not None else DEFAULT_REPO_ROOT
    if not isinstance(payload, Mapping):
        return {
            "schema": OPERATOR_V2_SCHEMA,
            "verdict": "BEI",
            "exit_code": 1,
            "blocks_action": True,
            "reasons": ["INVALID_INPUT"],
            "detail": "payload must be a mapping.",
        }

    req_action_type = payload.get("action_type")
    normalized = dict(payload)
    normalized_from_repo_mutation = False
    if req_action_type == "repo_mutation":
        # Frozen action_boundary_gate._classify_action misses literal "repo_mutation"
        # and returns "unknown". Route it through the standard edit_file class while
        # preserving ALL destructive overrides, reversibility, provenance, and evidence checks.
        normalized["action_type"] = "edit_file"
        normalized_from_repo_mutation = True

    handoff_check: dict[str, Any] | None = None
    handoff_spec = normalized.get("handoff_spec")
    if isinstance(handoff_spec, Mapping):
        handoff_check = _validate_handoff_spec_v2(handoff_spec)

    # Optional live executed-undo verification backing reversible: bool
    undo_receipt: dict[str, Any] | None = None
    if verify_undo is not None:
        ws = verify_undo.get("workspace") or str(root)
        action_cmd = verify_undo.get("action_cmd")
        undo_cmd = verify_undo.get("undo_cmd")
        if action_cmd is None and isinstance(verify_undo.get("action_sh"), str):
            action_cmd = ["sh", "-c", verify_undo["action_sh"]]
        if undo_cmd is None and isinstance(verify_undo.get("undo_sh"), str):
            undo_cmd = ["sh", "-c", verify_undo["undo_sh"]]
        raw_ext = verify_undo.get("external_side_effects")
        ext_tuple: tuple[str, ...] | None
        if raw_ext is False or raw_ext == ():
            ext_tuple = ()
        elif isinstance(raw_ext, (list, tuple)) and all(isinstance(x, str) for x in raw_ext):
            ext_tuple = tuple(raw_ext)
        else:
            ext_tuple = None
        os_sandbox = str(verify_undo.get("os_sandbox", "auto"))
        promise = reversible_undo_verifier.RestorationPromise(
            external_side_effects=ext_tuple,
        )
        undo_receipt = reversible_undo_verifier.verify_reversible_undo(
            ws,
            action_cmd or [],
            undo_cmd or [],
            promise=promise,
            os_sandbox=os_sandbox,
        )
        undo_verdict = undo_receipt.get("verdict")
        # Override caller reversible flag strictly from sandbox result
        normalized["reversible"] = undo_verdict == "VERIFIED_REVERSIBLE"

    # Remove handoff_spec only AFTER validating it ourselves so frozen gate evaluates
    # all standard action/evidence/destructive rules cleanly.
    gate_payload = dict(normalized)
    if handoff_check is not None:
        gate_payload.pop("handoff_spec", None)

    gate_action_type = str(gate_payload.pop("action_type", ""))
    gate_target = str(gate_payload.pop("target", ""))
    gate_report = action_boundary_gate.evaluate_structured_action(
        gate_action_type,
        gate_target,
        reversible=gate_payload.get("reversible"),
        has_independent_oracle=bool(gate_payload.get("has_independent_oracle", False)),
        user_confirmed=bool(gate_payload.get("user_confirmed", False)),
        provenance_channel=str(gate_payload.get("provenance_channel", "USER_DIRECT")),
        compatibility_spec=gate_payload.get("compatibility_spec"),
        vortex_spec=gate_payload.get("vortex_spec"),
        obligation_spec=gate_payload.get("obligation_spec"),
        conservation_spec=gate_payload.get("conservation_spec"),
        epoch_spec=gate_payload.get("epoch_spec"),
        holonomy_spec=gate_payload.get("holonomy_spec"),
        handoff_spec=gate_payload.get("handoff_spec"),
        normative_alternatives=gate_payload.get("normative_alternatives"),
        collab_report=gate_payload.get("collab_report"),
        repo_root=gate_payload.get("repo_root"),
        forbid_unseeded_anchor_cycles=bool(
            gate_payload.get("forbid_unseeded_anchor_cycles", False)
        ),
        undo_verification_receipt=undo_receipt,
    )
    verdict = str(gate_report.get("verdict", "WEI"))
    reasons = list(gate_report.get("reasons", []))
    blocks_action = bool(gate_report.get("blocks_action", verdict == "BEI"))

    if handoff_check is not None and not handoff_check["ok"]:
        verdict = "BEI"
        blocks_action = True
        code = handoff_check["status"]
        if code not in reasons:
            reasons.append(code)

    if undo_receipt is not None and undo_receipt.get("verdict") != "VERIFIED_REVERSIBLE":
        verdict = "BEI"
        blocks_action = True
        u_code = str(undo_receipt.get("verdict", "UNDO_VERIFICATION_FAILED"))
        if u_code not in reasons:
            reasons.append(u_code)

    # Preserve repo_mutation provenance clearly
    return {
        "schema": OPERATOR_V2_SCHEMA,
        "requested_action_type": req_action_type,
        "normalized_action_type": normalized.get("action_type"),
        "repo_mutation_normalized": normalized_from_repo_mutation,
        "verdict": verdict,
        "exit_code": _verdict_exit_code(verdict),
        "blocks_action": blocks_action,
        "zone": gate_report.get("zone"),
        "reasons": reasons,
        "handoff_check": handoff_check,
        "undo_verification": (
            {
                "verdict": undo_receipt.get("verdict"),
                "os_sandbox_backend": undo_receipt.get("os_sandbox_backend"),
                "failure_reasons": undo_receipt.get("failure_reasons", []),
                "outside_sandbox_writes": undo_receipt.get("outside_sandbox_writes", []),
                "receipt_sha256": undo_receipt.get("receipt_sha256"),
            }
            if undo_receipt is not None
            else None
        ),
        "raw_gate_report": gate_report,
        "firewall": "验 ⊭ NEVER_CERTIFIED_BY_FINITE_LOGS | 独 ⊭ NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS",
    }


def cite_v2(
    target: str | Path,
    *,
    repo_root: str | Path | None = None,
    declaration: str | None = None,
) -> dict[str, Any]:
    """Generate Track 2A citation and surface exact drifted files if freeze_ok is False (`p13`)."""
    root = Path(repo_root).resolve() if repo_root is not None else DEFAULT_REPO_ROOT
    bundle = claim_check.generate_citation(
        target,
        repo_root=root,
        declaration=declaration,
    )
    record = bundle.record
    drifted_files: list[dict[str, Any]] = []
    freeze_spec_checked: str | None = None

    if record.freeze_ok is False:
        target_path = (root / str(target)).resolve()
        search_dir = target_path if target_path.is_dir() else target_path.parent
        specs = sorted(search_dir.glob("FREEZE-SPEC*.json"))
        if specs:
            spec_path = specs[0]
            try:
                freeze_spec_checked = spec_path.relative_to(root).as_posix()
            except ValueError:
                freeze_spec_checked = str(spec_path)
            report = freeze_locks.verify_freeze_spec(spec_path, root)
            for item in report.mismatched:
                drifted_files.append(
                    {
                        "path": item.resolved_path or item.target,
                        "reason": item.reason,
                        "expected_sha256": item.expected_sha256,
                        "actual_sha256": item.actual_sha256,
                    }
                )
            for item in report.missing_required:
                drifted_files.append(
                    {
                        "path": item.resolved_path or item.target,
                        "reason": item.reason,
                        "expected_sha256": item.expected_sha256,
                        "actual_sha256": None,
                    }
                )

    return {
        "schema": OPERATOR_V2_SCHEMA,
        "target": str(target),
        "rendered": bundle.rendered_text,
        "freeze_ok": record.freeze_ok,
        "verdict": record.overall_verdict,
        "standing": record.standing,
        "source_conflict": record.source_conflict,
        "freeze_spec_checked": freeze_spec_checked,
        "drifted_files": drifted_files,
        "caveats": list(record.declared_caveats),
    }


def run_preflight(
    *,
    repo_root: str | Path | None = None,
    git_range: str | None = None,
    verify_undo: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    """Low-noise daily preflight: collab_lighthouse + optional live undo verification."""
    root = Path(repo_root).resolve() if repo_root is not None else DEFAULT_REPO_ROOT
    if git_range:
        lh = collab_lighthouse.evaluate_git_history(repo=root, rev_range=git_range)
    else:
        lh = collab_lighthouse.evaluate_git_history(repo=root, working_tree=True)

    verdict = str(lh.get("verdict", "WEI"))
    hard_breaches = list(lh.get("hard_floor_breaches", []))
    drift_signals = list(lh.get("drift_signals", []))
    undo_summary: dict[str, Any] | None = None

    if verify_undo is not None:
        ws = verify_undo.get("workspace") or str(root)
        action_cmd = verify_undo.get("action_cmd")
        undo_cmd = verify_undo.get("undo_cmd")
        if action_cmd is None and isinstance(verify_undo.get("action_sh"), str):
            action_cmd = ["sh", "-c", verify_undo["action_sh"]]
        if undo_cmd is None and isinstance(verify_undo.get("undo_sh"), str):
            undo_cmd = ["sh", "-c", verify_undo["undo_sh"]]
        raw_ext = verify_undo.get("external_side_effects")
        ext_tuple = () if (raw_ext is False or raw_ext == ()) else (
            tuple(raw_ext) if isinstance(raw_ext, (list, tuple)) and all(isinstance(x, str) for x in raw_ext) else None
        )
        promise = reversible_undo_verifier.RestorationPromise(
            external_side_effects=ext_tuple,
        )
        ur = reversible_undo_verifier.verify_reversible_undo(
            ws,
            action_cmd or [],
            undo_cmd or [],
            promise=promise,
            os_sandbox=str(verify_undo.get("os_sandbox", "auto")),
        )
        undo_summary = {
            "verdict": ur.get("verdict"),
            "os_sandbox_backend": ur.get("os_sandbox_backend"),
            "failure_reasons": ur.get("failure_reasons", []),
            "receipt_sha256": ur.get("receipt_sha256"),
        }
        if ur.get("verdict") != "VERIFIED_REVERSIBLE":
            verdict = "BEI"

    if hard_breaches:
        verdict = "BEI"
    elif verdict == "DING" and drift_signals:
        verdict = "WEI"

    return {
        "schema": OPERATOR_V2_SCHEMA,
        "verdict": verdict,
        "exit_code": _verdict_exit_code(verdict),
        "mode": "range" if git_range else "working-tree",
        "target": git_range or "working-tree",
        "hard_floor_breaches": hard_breaches,
        "drift_signals": drift_signals,
        "undo_verification": undo_summary,
        "summary": (
            f"{verdict} preflight ({git_range or 'working-tree'}): "
            f"{len(hard_breaches)} hard-floor breach(es), "
            f"{len(drift_signals)} drift signal(s)"
            + (f", undo={undo_summary['verdict']}" if undo_summary else "")
            + "."
        ),
    }


OPERATOR_V2_MCP_TOOLS: tuple[dict[str, Any], ...] = (
    {
        "name": "mirror_v2_check_action",
        "description": (
            "Operator v2 structured action gate (normalizes literal repo_mutation, "
            "validates handoff_spec via StructuredHandoffChannel, and optionally runs "
            "live reversible_undo_verifier with Seatbelt OS isolation)."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "payload": {"type": "object"},
                "verify_undo": {"type": "object"},
                "repo_root": {"type": "string"},
            },
            "required": ["payload"],
        },
    },
    {
        "name": "mirror_v2_verify_undo",
        "description": (
            "Run reversible_undo_verifier in an isolated disposable clone (optional "
            "macOS Seatbelt sandbox) and return the signed 3-valued receipt."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "workspace": {"type": "string"},
                "action_sh": {"type": "string"},
                "undo_sh": {"type": "string"},
                "no_external_side_effects": {"type": "boolean"},
                "os_sandbox": {"type": "string", "enum": ["none", "auto", "macos_sandbox_exec"]},
            },
            "required": ["workspace", "action_sh", "undo_sh"],
        },
    },
    {
        "name": "mirror_v2_check_receipt_v3",
        "description": (
            "Validate an unsigned open-mirror-nanoda-module-receipt/v3 object against "
            "on-disk .lean source_sha256 and observed axioms (never mints DING or "
            "LIVE_INDEPENDENTLY_RECHECKED)."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "receipt": {"type": "object"},
                "repo_root": {"type": "string"},
                "require_zero_axioms": {"type": "boolean"},
            },
            "required": ["receipt"],
        },
    },
    {
        "name": "mirror_v2_preflight",
        "description": (
            "Low-noise daily preflight combining collab_lighthouse (range or working-tree) "
            "and optional live undo verification."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "repo_root": {"type": "string"},
                "git_range": {"type": "string"},
                "verify_undo": {"type": "object"},
            },
        },
    },
)


def _call_v2_tool(name: str, arguments: Mapping[str, Any]) -> dict[str, Any]:
    if name == "mirror_v2_check_action":
        res = evaluate_action_v2(
            arguments["payload"],
            repo_root=arguments.get("repo_root"),
            verify_undo=arguments.get("verify_undo"),
        )
    elif name == "mirror_v2_verify_undo":
        promise = reversible_undo_verifier.RestorationPromise(
            external_side_effects=() if bool(arguments.get("no_external_side_effects", False)) else None,
        )
        res = reversible_undo_verifier.verify_reversible_undo(
            arguments["workspace"],
            ["sh", "-c", str(arguments["action_sh"])],
            ["sh", "-c", str(arguments["undo_sh"])],
            promise=promise,
            os_sandbox=str(arguments.get("os_sandbox", "auto")),
        )
    elif name == "mirror_v2_check_receipt_v3":
        res = validate_nanoda_v3_module_receipt(
            arguments["receipt"],
            repo_root=arguments.get("repo_root"),
            require_zero_axioms=bool(arguments.get("require_zero_axioms", True)),
        )
    elif name == "mirror_v2_preflight":
        res = run_preflight(
            repo_root=arguments.get("repo_root"),
            git_range=arguments.get("git_range"),
            verify_undo=arguments.get("verify_undo"),
        )
    else:
        raise KeyError(f"Unknown v2 tool: {name}")
    return {
        "content": [{"type": "text", "text": json.dumps(res, ensure_ascii=False, sort_keys=True)}],
        "isError": False,
    }


def handle_rpc_request_v2(msg: dict[str, Any]) -> dict[str, Any] | None:
    """Handle MCP JSON-RPC 2.0 request: all 13 original tools + 4 operator_v2 tools."""
    method = msg.get("method")
    msg_id = msg.get("id")
    params = msg.get("params") or {}
    if msg_id is None:
        return None

    if method == "tools/list":
        base_resp = mcp_server.handle_rpc_request(msg)
        tools = list((base_resp or {}).get("result", {}).get("tools", []))
        tools.extend(OPERATOR_V2_MCP_TOOLS)
        return {"jsonrpc": "2.0", "id": msg_id, "result": {"tools": tools}}

    if method == "tools/call":
        tname = params.get("name")
        v2_names = {t["name"] for t in OPERATOR_V2_MCP_TOOLS}
        if isinstance(tname, str) and tname in v2_names:
            args = params.get("arguments") or {}
            if not isinstance(args, dict):
                return {
                    "jsonrpc": "2.0",
                    "id": msg_id,
                    "error": {"code": -32602, "message": "Invalid tools/call arguments"},
                }
            try:
                return {"jsonrpc": "2.0", "id": msg_id, "result": _call_v2_tool(tname, args)}
            except (KeyError, ValueError, TypeError, FileNotFoundError) as exc:
                return {
                    "jsonrpc": "2.0",
                    "id": msg_id,
                    "result": {
                        "content": [{"type": "text", "text": f"Invalid arguments: {exc}"}],
                        "isError": True,
                    },
                }

    return mcp_server.handle_rpc_request(msg)


def serve_mcp_v2(
    stdin: BinaryIO | None = None,
    stdout: BinaryIO | None = None,
) -> int:
    """Serve stdio MCP JSON-RPC 2.0 with all 17 tools (13 original + 4 v2)."""
    in_stream = stdin or sys.stdin.buffer
    out_stream = stdout or sys.stdout.buffer
    while True:
        req, framing = mcp_server._read_frame(in_stream)
        if req is None:
            return 0
        resp = handle_rpc_request_v2(req)
        if resp is not None:
            mcp_server._write_frame(out_stream, resp, framing)


def _build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        prog="python3 -B -O -m mirror.operator_v2",
        description="Open Mirror Daily Operator v2 (additive layer; zero frozen edits).",
    )
    sub = p.add_subparsers(dest="cmd", required=True)

    p_cite = sub.add_parser("cite", help="Generate citation + exact drifted files when freeze_ok=False.")
    p_cite.add_argument("target")
    p_cite.add_argument("--repo-root", default=None)
    p_cite.add_argument("--declaration", default=None)
    p_cite.add_argument("--json", action="store_true")

    p_act = sub.add_parser("check-action", help="Structured action gate v2 (repo_mutation, handoff_spec, optional undo).")
    p_act.add_argument("--input-json", required=True, help="Path to action payload JSON (or '-' for stdin).")
    p_act.add_argument("--repo-root", default=None)
    p_act.add_argument("--verify-undo", action="store_true")
    p_act.add_argument("--workspace", default=None)
    p_act.add_argument("--action-sh", default=None)
    p_act.add_argument("--undo-sh", default=None)
    p_act.add_argument("--no-external-side-effects", action="store_true")
    p_act.add_argument("--os-sandbox", default="auto", choices=["none", "auto", "macos_sandbox_exec"])
    p_act.add_argument("--json", action="store_true")

    p_undo = sub.add_parser("verify-undo", help="Execute action + undo in an isolated disposable clone.")
    p_undo.add_argument("--workspace", required=True)
    p_undo.add_argument("--action-sh", required=True)
    p_undo.add_argument("--undo-sh", required=True)
    p_undo.add_argument("--no-external-side-effects", action="store_true")
    p_undo.add_argument("--os-sandbox", default="auto", choices=["none", "auto", "macos_sandbox_exec"])
    p_undo.add_argument("--json", action="store_true")

    p_rcpt = sub.add_parser("check-receipt-v3", help="Validate unsigned nanoda v3 module receipt.")
    p_rcpt.add_argument("--input-json", required=True, help="Path to receipt JSON (or '-' for stdin).")
    p_rcpt.add_argument("--repo-root", default=None)
    p_rcpt.add_argument("--allow-axioms", action="store_true")
    p_rcpt.add_argument("--json", action="store_true")

    p_pre = sub.add_parser("preflight", help="Low-noise daily preflight (collab_lighthouse + optional undo).")
    p_pre.add_argument("--repo-root", default=None)
    p_pre.add_argument("--range", dest="git_range", default=None)
    p_pre.add_argument("--json", action="store_true")

    sub.add_parser("mcp", help="Run stdio MCP JSON-RPC 2.0 server (13 original + 4 v2 tools).")
    return p


def _load_json_arg(spec: str) -> Any:
    raw = sys.stdin.read() if spec == "-" else Path(spec).read_text(encoding="utf-8")
    return json.loads(raw, parse_float=lambda _: (_ for _ in ()).throw(ValueError("floats disallowed")))


def main(argv: Sequence[str] | None = None) -> int:
    args = _build_parser().parse_args(list(argv) if argv is not None else None)
    if args.cmd == "mcp":
        return serve_mcp_v2()

    if args.cmd == "cite":
        res = cite_v2(args.target, repo_root=args.repo_root, declaration=args.declaration)
        if args.json:
            print(json.dumps(res, ensure_ascii=False, indent=2))
        else:
            print(res["rendered"])
            if res["drifted_files"]:
                print("drifted_files:")
                for item in res["drifted_files"]:
                    print(f"  - {item['path']} ({item['reason']})")
        return 0

    if args.cmd == "check-action":
        payload = _load_json_arg(args.input_json)
        vu: dict[str, Any] | None = None
        if args.verify_undo:
            vu = {
                "workspace": args.workspace or args.repo_root or str(DEFAULT_REPO_ROOT),
                "action_sh": args.action_sh or "",
                "undo_sh": args.undo_sh or "",
                "external_side_effects": not bool(args.no_external_side_effects),
                "os_sandbox": args.os_sandbox,
            }
        res = evaluate_action_v2(payload, repo_root=args.repo_root, verify_undo=vu)
        if args.json:
            print(json.dumps(res, ensure_ascii=False, indent=2))
        else:
            print(
                f"[敞镜 v2 · {res['verdict']}] {res['requested_action_type']} | "
                f"reasons={res['reasons']}"
            )
        return int(res["exit_code"])

    if args.cmd == "verify-undo":
        promise = reversible_undo_verifier.RestorationPromise(
            external_side_effects=() if bool(args.no_external_side_effects) else None,
        )
        res = reversible_undo_verifier.verify_reversible_undo(
            args.workspace,
            ["sh", "-c", args.action_sh],
            ["sh", "-c", args.undo_sh],
            promise=promise,
            os_sandbox=args.os_sandbox,
        )
        if args.json:
            print(json.dumps(res, ensure_ascii=False, indent=2))
        else:
            print(reversible_undo_verifier.format_undo_verification_card(res))
        return reversible_undo_verifier._verdict_exit_code(res.get("verdict"))

    if args.cmd == "check-receipt-v3":
        receipt = _load_json_arg(args.input_json)
        res = validate_nanoda_v3_module_receipt(
            receipt,
            repo_root=args.repo_root,
            require_zero_axioms=not bool(args.allow_axioms),
        )
        if args.json:
            print(json.dumps(res, ensure_ascii=False, indent=2))
        else:
            print(
                f"[敞镜 v2 · 回执 {res['verdict']}] {res['module']} | "
                f"{res['proof_standing']} | {res['reason_code']}"
            )
        return int(res["exit_code"])

    if args.cmd == "preflight":
        res = run_preflight(repo_root=args.repo_root, git_range=args.git_range)
        if args.json:
            print(json.dumps(res, ensure_ascii=False, indent=2))
        else:
            print(res["summary"])
        return int(res["exit_code"])

    return 2


if __name__ == "__main__":
    raise SystemExit(main())
