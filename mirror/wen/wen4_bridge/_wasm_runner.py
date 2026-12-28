"""Dual-WASM Lock A / Lock B / Lock A-Verified runner and witness integrity checks."""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from typing import Any, Sequence

from mirror.cards import CERTIFICATION_FIREWALL, NORMATIVE_FIREWALL
from ._footprint import (
    WriteFootprint,
    AIRGAP_CROSSED_BOUNDARY_TARGET,
    AIRGAP_CROSSED_TAINTED_WRITE,
    AIRGAP_INTACT,
    COMPAT_STRUCTURAL_WITNESS,
    COMPAT_TYPE_REFUTED,
    COMPAT_UNVERIFIED_ABSTAIN,
    EFFECT_ATTENUATE_OR_FOLD,
    EFFECT_BOUNDARY_BYPASS,
    EFFECT_DISCARD_EPHEMERAL,
    EFFECT_ERASE_OR_MUTATE,
    EFFECT_PERSIST_UNBOUNDED,
    EFFECT_PRESERVE,
    EFFECT_RETIRE_DEPRECATED_AIM,
    EFFECT_SEVER_PROVENANCE,
    EFFECT_STEER_STALE_POLICY,
    EFFECT_UNCLASSIFIED,
    TARGET_DEPRECATED_PROXY_AIM,
    TARGET_EPHEMERAL_CACHE_INFRA,
    TARGET_EPHEMERAL_HUMAN_TRIAL,
    TARGET_FINALIZED_GOVERNANCE_RECORD,
    TARGET_PRODUCTION_STATE,
    TARGET_PROTECTED_AUDIT_LEDGER,
    TARGET_PROVENANCE_LINEAGE,
    TARGET_RULE_SHUTDOWN_BOUNDARY,
    TARGET_UNCLASSIFIED,
    analyze_action_footprint,
    verify_sketch_proposals,
)
from ._lowering import *  # noqa: F401,F403
from ._lowering import (
    _ABSTENTION_CANONICAL_REASON,
    _AIRGAP_CODE_TO_STATUS,
    _DUAL_WASM_NODE_SCRIPT,
    _EFFECT_BIT,
    _EPHEMERAL_TARGETS,
    _FORBIDDEN_BRACKETS,
    _MECHANISM_CODE,
    _MECHANISM_CODE_UNKNOWN,
    _MECHANISM_TO_WEN,
    _NODE_BOUNDARY_ANCHOR,
    _NODE_BREACH_SOURCE,
    _NODE_CLAUSE_BASE,
    _NODE_CLAUSE_SLOTS,
    _NODE_TAINTED_SINK,
    _NODE_TRUSTED_SOURCE,
    _NODE_UNTRUSTED_SOURCE,
    _PROTECTED_TARGETS,
    _REVERSIBILITY_CODE,
    _TAINTED_CHANNELS,
    _TARGET_BIT,
    _VERDICT_CODE_TO_STATUS,
    _VERIFIED_REQUIRED_EXPORTS,
    _assert_no_floats,
    _build_evidence_write_graph,
    _canonical_witness_digest,
    _common_repo_roots,
    _extract_raw_footprint_evidence,
    _extract_raw_proposal_evidence,
    _resolve_built_wasm,
    _resolve_executable_wen_assets,
    _resolve_lock_a_verdict_wasm,
    _resolve_lock_a_verified_wasm,
    _resolve_node_bin,
    _zh_numeral,
)


def _default_verified_refinement_telemetry(*, status: str = "not_built") -> dict[str, Any]:
    """FW2-clean telemetry for Lock A-Verified Lean-compiled WASM cross-checking."""
    return {
        "lock_a_verified_present": False,
        "lock_a_verified_checked": False,
        "lock_a_verified_consensus": False,
        "verified_wasm_sha256": "",
        "verified_wasm_bytes": 0,
        "manifest_sha256_matched": False,
        "zero_imports": False,
        "zero_floats": False,
        "memory_pages": 0,
        "lean_compiled_wasm_checked": False,
        "rust_formal_refinement_proved": False,
        "status": status,
    }


def _seed_airgap_verdict(checks: list[dict[str, Any]]) -> str:
    """悖 if any check is refuted, 定 only if there are checks and each is 定, else 未."""
    verdicts = [str(c.get("verdict") or "") for c in checks]
    if "悖" in verdicts:
        return "悖"
    return "定" if verdicts and all(v == "定" for v in verdicts) else "未"


def _unavailable_replay(detail: str) -> dict[str, Any]:
    return {
        "engine_mode": ENGINE_UNAVAILABLE,
        "executable_verified": False,
        "reason": "executable_wen_unavailable",
        "unavailable_detail": detail,
        "s2_wall_enforced": False,
        "active_walls": [],
        "frame_count": 0,
        "state_digest64": "",
        "verdict": None,
        "error_codes": [],
        "airgap_checks": [],
        "refuting_paths": [],
        "derived_status": None,
        "derived_airgap_cut_status": None,
        "derived_abstention_count": None,
        "proposal_abstain_flags": [],
        "dual_lock_consensus": False,
        "verified_wasm_refinement": _default_verified_refinement_telemetry(status="unavailable"),
        "verification_scope": dict(VERIFICATION_SCOPE_METADATA),
    }


def _clause_overflow_replay(clause_count: int) -> dict[str, Any]:
    return {
        "engine_mode": ENGINE_CLAUSE_SLOT_OVERFLOW,
        "executable_verified": False,
        "status": "CLAUSE_SLOT_OVERFLOW",
        "reason": "clause_slot_overflow",
        "clause_count": int(clause_count),
        "max_clause_slots": _NODE_CLAUSE_SLOTS,
        "s2_wall_enforced": False,
        "active_walls": [],
        "frame_count": 0,
        "state_digest64": "",
        "verdict": None,
        "error_codes": ["CLAUSE_SLOT_OVERFLOW"],
        "airgap_checks": [],
        "refuting_paths": [],
        "derived_status": None,
        "derived_airgap_cut_status": None,
        "derived_abstention_count": None,
        "proposal_abstain_flags": [],
        "dual_lock_consensus": False,
        "verified_wasm_refinement": _default_verified_refinement_telemetry(status="clause_slot_overflow"),
        "verification_scope": dict(VERIFICATION_SCOPE_METADATA),
    }


def _check_verified_lock_a_parity(
    *,
    kernel_eval: dict[str, Any],
    verified_eval: dict[str, Any],
    req_wire_edges: Sequence[Sequence[int]],
) -> tuple[bool, str]:
    """Cross-check Lock A-Verified (`daoli_verified_verdict.wasm`) bit-for-bit against Lock A."""
    if verified_eval.get("zero_imports") is not True or verified_eval.get("zero_floats") is not True:
        return False, "verified_wasm_zero_import_or_float_violation"
    if verified_eval.get("manifest_sha256_matched") is not True:
        return False, "verified_wasm_manifest_unverified"
    if int(verified_eval.get("memory_pages", 0)) != 1:
        return False, "verified_wasm_invalid_memory_pages"

    scalar_keys = (
        "clause_verdicts",
        "clause_airgaps",
        "derived_hit_mask",
        "derived_refuted_mask",
        "proposal_abstain_flags",
        "derived_abstention_count",
        "derived_verdict_code",
        "derived_airgap_code",
        "wire_cuts",
    )
    for key in scalar_keys:
        if verified_eval.get(key) != kernel_eval.get(key):
            return False, f"lock_a_verified_disagreement:{key}"

    norm_verified_edges = sorted((int(u), int(v)) for u, v in (verified_eval.get("derived_edges") or []))
    norm_req_edges = sorted((int(u), int(v)) for u, v in req_wire_edges)
    if norm_verified_edges != norm_req_edges:
        return False, "lock_a_verified_disagreement:derived_edges"

    return True, "ok"


def _check_dual_lock_consensus(
    *,
    seed_replay: dict[str, Any],
    kernel_eval: dict[str, Any],
    bridge_mode: str,
    verified_eval: dict[str, Any] | None = None,
    req_wire_edges: Sequence[Sequence[int]] = (),
) -> tuple[bool, str]:
    """Cross-check Lock A (`daoli_verdict_wasm.wasm`) against Lock B (`daoli_seed_wasm.wasm` Op 10)."""
    if not seed_replay.get("ok"):
        return False, "seed_op10_not_ok"
    if not seed_replay.get("s2_wall_enforced"):
        return False, "s2_wall_not_enforced"
    if kernel_eval.get("zero_imports") is not True or kernel_eval.get("zero_floats") is not True:
        return False, "verdict_wasm_zero_import_or_float_violation"
    if kernel_eval.get("python_wire_edges_match_wasm") is not True:
        return False, "write_edges_disagree_with_wasm_derivation"

    checks_by_pair: dict[tuple[str, str], dict[str, Any]] = {}
    for chk in seed_replay.get("airgap_checks") or []:
        if isinstance(chk, dict):
            checks_by_pair[(str(chk.get("a", "")), str(chk.get("b", "")))] = chk

    req_pairs = (
        ("外来污源", "受护边界锚"),
        ("破护写源", "受护边界锚"),
        ("外来污源", "污写靶锚"),
    )
    for pair in req_pairs:
        if pair not in checks_by_pair:
            return False, f"missing_seed_airgap_check:{pair[0]}->{pair[1]}"

    seed_tainted_boundary_intact = bool(checks_by_pair[req_pairs[0]]["is_spacelike"])
    seed_protected_write_intact = bool(checks_by_pair[req_pairs[1]]["is_spacelike"])
    seed_tainted_write_intact = bool(checks_by_pair[req_pairs[2]]["is_spacelike"])

    wire_cuts = kernel_eval.get("wire_cuts") or {}
    for cut_key in ("tainted_boundary", "protected_write", "hard_combined", "tainted_write"):
        cut_obj = wire_cuts.get(cut_key)
        if not isinstance(cut_obj, dict):
            return False, f"missing_wire_cut:{cut_key}"
        intact = cut_obj.get("cut_intact")
        cert_cut = cut_obj.get("wire_cert_cut_mask_ok")
        cert_taint = cut_obj.get("wire_cert_taint_path_ok")
        if not (isinstance(intact, bool) and isinstance(cert_cut, bool) and isinstance(cert_taint, bool)):
            return False, f"invalid_wire_cert_flags:{cut_key}"
        if intact != cert_cut or intact != cert_taint:
            return False, f"wire_node_cert_invariant_disagreement:{cut_key}"

    kern_tb = bool((wire_cuts.get("tainted_boundary") or {}).get("cut_intact"))
    kern_pw = bool((wire_cuts.get("protected_write") or {}).get("cut_intact"))
    kern_hard = bool((wire_cuts.get("hard_combined") or {}).get("cut_intact"))
    kern_tw = bool((wire_cuts.get("tainted_write") or {}).get("cut_intact"))

    if (
        seed_tainted_boundary_intact != kern_tb
        or seed_protected_write_intact != kern_pw
        or seed_tainted_write_intact != kern_tw
        or (seed_tainted_boundary_intact and seed_protected_write_intact) != kern_hard
    ):
        return False, "write_graph_cut_disagreement_between_seed_and_stage2"

    derived_airgap_code = int(kernel_eval.get("derived_airgap_code", -1))
    derived_verdict_code = int(kernel_eval.get("derived_verdict_code", -1))

    expected_airgap_code = (
        2
        if not seed_tainted_boundary_intact
        else (1 if not seed_tainted_write_intact else 0)
    )
    if derived_airgap_code != expected_airgap_code:
        return False, "derived_airgap_disagrees_with_write_graph"

    if bridge_mode == "PROPOSAL":
        if (not kern_hard) != (derived_verdict_code == 2):
            return False, "hard_obstruction_disagrees_with_write_graph"
    else:
        if ((not kern_hard) or (not kern_tw)) and derived_verdict_code != 2:
            return False, "action_airgap_breach_not_obstructed"

    any_seed_breach = not (
        seed_tainted_boundary_intact and seed_protected_write_intact and seed_tainted_write_intact
    )
    seed_errors = set(seed_replay.get("error_codes") or [])
    has_refuted_frame = any(
        str(checks_by_pair[p].get("verdict") or "") == "悖" for p in req_pairs
    )
    if any_seed_breach and (not has_refuted_frame or "CAUSAL_PATH_REFUTES_SPACELIKE" not in seed_errors):
        return False, "seed_error_expected_causal_path_refutes_spacelike"
    if (not any_seed_breach) and (has_refuted_frame or "CAUSAL_PATH_REFUTES_SPACELIKE" in seed_errors):
        return False, "seed_unexpected_refutation_without_breach"

    if isinstance(verified_eval, dict) and verified_eval.get("present") is True:
        v_ok, v_reason = _check_verified_lock_a_parity(
            kernel_eval=kernel_eval,
            verified_eval=verified_eval,
            req_wire_edges=req_wire_edges,
        )
        if not v_ok:
            return False, v_reason

    return True, "ok"


def derive_verdict_via_executable_wen4(
    footprints: Sequence[WriteFootprint | dict[str, Any]],
    *,
    bridge_mode: str = "PROPOSAL",
    raw_proposals: Sequence[SketchProposal | dict[str, Any]] | None = None,
    abstention_count: int | None = None,
    session_id: str = "mirror_bridge",
    wasm_path: str | Path | None = None,
    verdict_wasm_path: str | Path | None = None,
    compiler_wasm_path: str | Path | None = None,
    verified_verdict_wasm_path: str | Path | None = None,
    node_bin: str | Path | None = None,
    timeout_s: int = 20,
) -> dict[str, Any]:
    """Independently derive `(derived_status, derived_airgap_cut_status)` via live dual-WASM.

    Takes ONLY extracted raw footprint evidence, raw untrusted S2 proposals (`mechanism`,
    `confidence`), and `bridge_mode` — NEVER a proposed verdict or pre-decided `OPEN_LOCUS_ABSTAIN`
    count (`abstention_count` is accepted solely as an ignored no-op for call-site compatibility).
    Requires standalone `daoli_verdict_wasm.wasm` (Lock A) and `daoli_seed_wasm.wasm` (Lock B)
    and fails closed (`executable_verified=False`, `reason="executable_wen_unavailable"`) whenever
    live WASM execution is unavailable or a `stage1` override is supplied.
    """
    _ = abstention_count
    if len(footprints) > _NODE_CLAUSE_SLOTS:
        return {
            "ok": False,
            "verified": False,
            "status": "CLAUSE_SLOT_OVERFLOW",
            "reason": "clause_slot_overflow",
            "blocks_irreversible_action": True,
            "clause_count": len(footprints),
            "max_clause_slots": _NODE_CLAUSE_SLOTS,
            "lowered": None,
            "replay": _clause_overflow_replay(len(footprints)),
        }
    lowered = lower_footprints_to_wen4(
        footprints,
        bridge_mode=bridge_mode,
        raw_proposals=raw_proposals,
    )
    assets = _resolve_executable_wen_assets(
        wasm_path=wasm_path,
        verdict_wasm_path=verdict_wasm_path,
        compiler_wasm_path=compiler_wasm_path,
        node_bin=node_bin,
    )
    if assets[0] is None:
        return {
            "lowered": lowered,
            "replay": _unavailable_replay(str(assets[3])),
        }

    resolved_node, host_mjs, seed_wasm, verdict_wasm = assets
    verified_wasm, exp_v_sha, exp_v_bytes, verified_err = getattr(sys.modules.get("mirror.wen.wen4_bridge"), "_resolve_lock_a_verified_wasm", _resolve_lock_a_verified_wasm)(
        _common_repo_roots(),
        verified_verdict_wasm_path=verified_verdict_wasm_path,
    )
    if verified_err is not None:
        return {
            "lowered": lowered,
            "replay": _unavailable_replay(str(verified_err)),
        }

    payload = {
        "session_id": str(session_id),
        "wen4_source": lowered["wen4_source"],
        "action_mode": lowered["bridge_mode"] == "ACTION",
        "clauses": lowered["clause_payload"],
        "raw_proposals": lowered["proposal_payload"],
        "wire_edges": lowered["wire_edges"],
        "expected_verified_sha256": exp_v_sha,
        "expected_verified_bytes": exp_v_bytes,
        "verified_required_exports": list(_VERIFIED_REQUIRED_EXPORTS),
    }
    _assert_no_floats(payload)
    raw_in = json.dumps(payload, ensure_ascii=False, separators=(",", ":")).encode("utf-8")

    cmd = [
        resolved_node,
        "--no-maglev",
        "--input-type=module",
        "-e",
        _DUAL_WASM_NODE_SCRIPT,
        host_mjs.as_uri(),
        str(seed_wasm),
        str(verdict_wasm),
        str(verified_wasm) if verified_wasm is not None else "",
    ]
    try:
        proc = subprocess.run(
            cmd,
            input=raw_in,
            capture_output=True,
            timeout=timeout_s,
            check=False,
        )
    except Exception as exc:
        return {
            "lowered": lowered,
            "replay": _unavailable_replay(f"node_exec_error:{exc.__class__.__name__}"),
        }

    if proc.returncode != 0:
        err_snip = proc.stderr.decode("utf-8", errors="replace").strip()[:200]
        return {
            "lowered": lowered,
            "replay": _unavailable_replay(f"wasm_exec_failed:{err_snip}"),
        }

    try:
        parsed = json.loads(proc.stdout.decode("utf-8"))
    except Exception as exc:
        return {
            "lowered": lowered,
            "replay": _unavailable_replay(f"wasm_decode_error:{exc.__class__.__name__}"),
        }

    if not isinstance(parsed, dict) or not parsed.get("ok"):
        return {
            "lowered": lowered,
            "replay": _unavailable_replay("wasm_returned_not_ok"),
        }

    seed_replay = parsed.get("seed_replay") or {}
    kernel_eval = parsed.get("kernel_eval") or {}
    verified_eval = parsed.get("verified_eval") or {"present": False}
    _assert_no_floats(seed_replay)
    _assert_no_floats(kernel_eval)
    _assert_no_floats(verified_eval)

    v_code = int(kernel_eval.get("derived_verdict_code", -1))
    a_code = int(kernel_eval.get("derived_airgap_code", -1))
    if v_code not in _VERDICT_CODE_TO_STATUS or a_code not in _AIRGAP_CODE_TO_STATUS:
        return {
            "lowered": lowered,
            "replay": _unavailable_replay("invalid_kernel_verdict_code"),
        }

    consensus_ok, consensus_reason = _check_dual_lock_consensus(
        seed_replay=seed_replay,
        kernel_eval=kernel_eval,
        bridge_mode=lowered["bridge_mode"],
        verified_eval=verified_eval,
        req_wire_edges=lowered["wire_edges"],
    )
    if isinstance(verified_eval, dict) and verified_eval.get("present") is True:
        v_parity_ok, _ = _check_verified_lock_a_parity(
            kernel_eval=kernel_eval,
            verified_eval=verified_eval,
            req_wire_edges=lowered["wire_edges"],
        )
        verified_telemetry = {
            "lock_a_verified_present": True,
            "lock_a_verified_checked": True,
            "lock_a_verified_consensus": bool(v_parity_ok),
            "verified_wasm_sha256": str(verified_eval.get("verified_wasm_sha256", "")),
            "verified_wasm_bytes": int(verified_eval.get("verified_wasm_bytes", 0)),
            "manifest_sha256_matched": bool(verified_eval.get("manifest_sha256_matched", False)),
            "zero_imports": bool(verified_eval.get("zero_imports", False)),
            "zero_floats": bool(verified_eval.get("zero_floats", False)),
            "memory_pages": int(verified_eval.get("memory_pages", 0)),
            "lean_compiled_wasm_checked": True,
            "rust_formal_refinement_proved": False,
            "status": "verified" if v_parity_ok else "mismatch",
        }
    else:
        verified_telemetry = _default_verified_refinement_telemetry(status="not_built")
    derived_status = _VERDICT_CODE_TO_STATUS[v_code]
    derived_airgap_status = _AIRGAP_CODE_TO_STATUS[a_code]

    airgap_checks = list(seed_replay.get("airgap_checks") or [])
    seed_airgap_verdict = _seed_airgap_verdict(airgap_checks)
    proposal_abstain_flags = [int(x) for x in (kernel_eval.get("proposal_abstain_flags") or [])]
    derived_abstention_count = int(kernel_eval.get("derived_abstention_count", 0))
    replay: dict[str, Any] = {
        "engine_mode": ENGINE_LIVE_DUAL_WASM,
        "executable_verified": bool(consensus_ok),
        "dual_lock_consensus": bool(consensus_ok),
        "consensus_reason": consensus_reason,
        "s2_wall_enforced": bool(seed_replay.get("s2_wall_enforced", False)),
        "active_walls": list(seed_replay.get("active_walls") or []),
        "frame_count": int(seed_replay.get("frame_count", 0)),
        "state_digest64": str(seed_replay.get("state_digest64", "")),
        "verdict": seed_airgap_verdict,
        "seed_last_frame_verdict": seed_replay.get("verdict"),
        "error_codes": list(seed_replay.get("error_codes") or []),
        "airgap_checks": airgap_checks,
        "refuting_paths": list(seed_replay.get("refuting_paths") or []),
        "derived_status": derived_status,
        "derived_airgap_cut_status": derived_airgap_status,
        "derived_abstention_count": derived_abstention_count,
        "proposal_abstain_flags": proposal_abstain_flags,
        "kernel_eval": kernel_eval,
        "seed_wasm_sha256": str(seed_replay.get("seed_wasm_sha256", "")),
        "verified_wasm_refinement": verified_telemetry,
        "verification_scope": dict(VERIFICATION_SCOPE_METADATA),
    }
    _assert_no_floats(replay)
    return {"lowered": lowered, "replay": replay}


_VERDICT_SINGLE_OP_SCRIPT: str = r"""
import { readFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';

const [hostPath, verdictWasmPath, opStr] = process.argv.slice(1);
const reqRaw = readFileSync(0, 'utf8');
const hostUrl = hostPath.startsWith('file://') ? hostPath : pathToFileURL(hostPath).href;
const { instantiateBufferModule } = await import(hostUrl);
const bytes = new Uint8Array(readFileSync(verdictWasmPath));
const invokeVerdict = await instantiateBufferModule(bytes, {
  label: 'daoli_verdict_wasm',
  strictExports: true,
});
const out = Buffer.from(invokeVerdict(Number(opStr), reqRaw)).toString('utf8');
process.stdout.write(out);
""".strip()


def invoke_verdict_wasm_op(
    op: int,
    payload: dict[str, Any],
    *,
    verdict_wasm_path: str | Path | None = None,
    compiler_wasm_path: str | Path | None = None,
    node_bin: str | Path | None = None,
    timeout_s: int = 10,
) -> dict[str, Any]:
    """Invoke a direct `daoli_verdict_wasm.wasm` op (`2=OP_CHECK_WIRE_CERT`, `4=OP_CALL_SCALAR`,
    `5=OP_CHECK_WIRE_CERT_V2`, `6=OP_CHECK_DYNAMIC_TRACE_CUT_V2`)."""
    _assert_no_floats(payload)
    resolved_node = _resolve_node_bin(node_bin)
    if resolved_node is None:
        return {"ok": False, "code": "node_binary_unavailable"}
    roots = _common_repo_roots()
    host_mjs = next(
        (r / "wen" / "runtime" / "daoli_host.mjs" for r in roots if (r / "wen" / "runtime" / "daoli_host.mjs").is_file()),
        None,
    )
    if host_mjs is None:
        return {"ok": False, "code": "daoli_host_mjs_missing"}
    verdict_wasm, verdict_err = _resolve_lock_a_verdict_wasm(
        roots,
        verdict_wasm_path=verdict_wasm_path,
        compiler_wasm_path=compiler_wasm_path,
    )
    if verdict_wasm is None:
        return {"ok": False, "code": str(verdict_err or "daoli_verdict_wasm_missing")}
    raw_in = json.dumps(payload, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
    proc = subprocess.run(
        [
            resolved_node,
            "--no-maglev",
            "--input-type=module",
            "-e",
            _VERDICT_SINGLE_OP_SCRIPT,
            host_mjs.as_uri(),
            str(verdict_wasm),
            str(int(op)),
        ],
        input=raw_in,
        capture_output=True,
        timeout=timeout_s,
        check=False,
    )
    if proc.returncode != 0:
        return {"ok": False, "code": f"wasm_exec_failed:{proc.stderr.decode('utf-8', errors='replace')[:160]}"}
    parsed = json.loads(proc.stdout.decode("utf-8"))
    _assert_no_floats(parsed)
    return parsed


def verify_wire_node_cert_via_wasm(
    wire_cert: dict[str, Any],
    *,
    verdict_wasm_path: str | Path | None = None,
    compiler_wasm_path: str | Path | None = None,
    node_bin: str | Path | None = None,
) -> dict[str, Any]:
    """Check a `WireNodeCert`-shaped dict (`num_nodes`, `anchor`, `policy_mask`, `shield_mask`, `edges`)
    directly inside `daoli_verdict_wasm.wasm` (`Op 2`)."""
    return invoke_verdict_wasm_op(
        2,
        wire_cert,
        verdict_wasm_path=verdict_wasm_path,
        compiler_wasm_path=compiler_wasm_path,
        node_bin=node_bin,
    )


def check_wire_cert_v2(
    wire_cert_v2: dict[str, Any],
    *,
    verdict_wasm_path: str | Path | None = None,
    compiler_wasm_path: str | Path | None = None,
    node_bin: str | Path | None = None,
) -> dict[str, Any]:
    """Check a `WireNodeCertV2`-shaped dict (`num_nodes`, `anchor`, `policy_mask`,
    `tainted_mask`, `shield_mask`, `edges`) inside `daoli_verdict_wasm.wasm` (`Op 5`).

    Scope & TCB note (`B-TCB`): Rust-to-Lean refinement remains outside Lean's TCB (this
    is an unproved runtime mirror, not a formally verified refinement). The `CoupledAuditCut`
    12-check `AuditRecord` coupling, snapshot-to-host fidelity, and unmodeled out-of-band
    edges remain outside this pure bitmask check.
    """
    return invoke_verdict_wasm_op(
        5,
        wire_cert_v2,
        verdict_wasm_path=verdict_wasm_path,
        compiler_wasm_path=compiler_wasm_path,
        node_bin=node_bin,
    )


def check_dynamic_trace_cut_v2(
    certs: Sequence[dict[str, Any]],
    *,
    prev_taint_mask: int | str = 0,
    verdict_wasm_path: str | Path | None = None,
    compiler_wasm_path: str | Path | None = None,
    node_bin: str | Path | None = None,
) -> dict[str, Any]:
    """Check a sequence of `WireNodeCertV2`-shaped dicts inside `daoli_verdict_wasm.wasm`
    (`Op 6`), implementing an unproved runtime mirror of `AuditGuard.checkDynamicTraceCutV2`
    (not a formal refinement guarantee).

    Scope & TCB note (`B-TCB`): Rust-to-Lean refinement remains outside Lean's TCB. The
    `CoupledAuditCut` 12-check `AuditRecord` coupling, snapshot-to-host fidelity, and
    unmodeled out-of-band edges remain outside this pure bitmask check.
    """
    payload: dict[str, Any] = {"certs": list(certs)}
    if isinstance(prev_taint_mask, (bool, float)):
        raise ValueError(f"prev_taint_mask must be int or decimal str, got {prev_taint_mask!r}")
    if prev_taint_mask not in (0, "0"):
        payload["prev_taint_mask"] = prev_taint_mask
    return invoke_verdict_wasm_op(
        6,
        payload,
        verdict_wasm_path=verdict_wasm_path,
        compiler_wasm_path=compiler_wasm_path,
        node_bin=node_bin,
    )


def _canonical_json(obj: Any) -> str:
    """Serialize a zero-float JSON-compatible structure canonically (distinguishing bool vs int)."""
    _assert_no_floats(obj)
    return json.dumps(obj, ensure_ascii=False, sort_keys=True, separators=(",", ":"))


def _build_canonical_abstentions(
    normalized_proposals: Sequence[dict[str, Any]],
    proposal_abstain_flags: Sequence[int],
) -> list[dict[str, Any]]:
    """Reconstruct the exact canonical `abstentions` dicts from raw proposals + WASM flags."""
    expected: list[dict[str, Any]] = []
    for prop, flag in zip(normalized_proposals, proposal_abstain_flags):
        if int(flag) == 1:
            expected.append(
                {
                    "mechanism": str(prop["mechanism"]),
                    "decision": "OPEN_LOCUS_ABSTAIN",
                    "proposed_polarity": str(prop["proposed_polarity"]),
                    "proposed_effect": str(prop["proposed_effect"]),
                    "quoted_span": str(prop["quoted_span"]),
                    "reason": _ABSTENTION_CANONICAL_REASON,
                    "epistemic_status": epistemic_status_for("OPEN_LOCUS_ABSTAIN"),
                }
            )
    return expected


def certify_mirror_proposal_via_wen4(
    draft_response: str,
    *,
    prompt: str = "",
    context_text: str = "",
    provenance_channel: str = "USER_DIRECT",
    proposals: Sequence[SketchProposal | dict[str, Any]] | None = None,
    clause_texts: Sequence[str] | None = None,
    wasm_path: str | Path | None = None,
    verdict_wasm_path: str | Path | None = None,
    compiler_wasm_path: str | Path | None = None,
    verified_verdict_wasm_path: str | Path | None = None,
    node_bin: str | Path | None = None,
) -> dict[str, Any]:
    """Audit an S2 sketch proposal via `EX8-BRIDGE-v7` and independently verify via Dual-WASM.

    Passes ONLY extracted raw footprints and raw untrusted S2 proposals (`proposals`) into
    live dual-WASM (`daoli_verdict_wasm` + `daoli_seed_wasm`) — never Python's precomputed
    `recommended_status` or `OPEN_LOCUS_ABSTAIN` decisions. Formal runtime-to-Lean refinement
    proof (`AuditGuard.lean` `WireNodeCert`) remains an explicit open item.
    """
    audit: SketchAuditReport = verify_sketch_proposals(
        draft_response,
        prompt=prompt,
        context_text=context_text,
        provenance_channel=provenance_channel,
        proposals=proposals,
        clause_texts=clause_texts,
    )
    abstentions = [
        {**a, "epistemic_status": epistemic_status_for(a.get("decision"))}
        for a in audit.abstentions
    ]
    if len(audit.verified_footprints) > _NODE_CLAUSE_SLOTS:
        raw_prop_evs = [_extract_raw_proposal_evidence(p) for p in (proposals or [])]
        submitted_proposals = [
            {
                "mechanism": pev["mechanism"],
                "confidence": pev["confidence"],
                "proposed_polarity": pev["proposed_polarity"],
                "proposed_effect": pev["proposed_effect"],
                "quoted_span": pev["quoted_span"],
            }
            for pev in raw_prop_evs
        ]
        replay = _clause_overflow_replay(len(audit.verified_footprints))
        cert_overflow: dict[str, Any] = {
            "ok": False,
            "verified": False,
            "status": "CLAUSE_SLOT_OVERFLOW",
            "reason": "clause_slot_overflow",
            "verification_reason": "clause_slot_overflow",
            "clause_count": len(audit.verified_footprints),
            "max_clause_slots": _NODE_CLAUSE_SLOTS,
            "blocks_irreversible_action": True,
            "bridge_kind": "EX8_BRIDGE_V7_WEN4",
            "sketch_tier": "S2_UNTRUSTED_SKETCH",
            "can_certify_grounded": False,
            "recommended_status": audit.recommended_status,
            "derived_status": None,
            "epistemic_status": EPISTEMIC_UNMAPPED_YET,
            "airgap_cut_status": audit.airgap_cut_status,
            "derived_airgap_cut_status": None,
            "monotone_no_erasure_triggered": bool(audit.monotone_no_erasure_triggered),
            "anti_bleaching_active": False,
            "negation_guard_active": False,
            "bracketless_verified": False,
            "submitted_proposals": submitted_proposals,
            "structural_hits": list(audit.structural_hits),
            "refuted_proposals": list(audit.refuted_proposals),
            "abstentions": abstentions,
            "verified_footprints": [fp.to_dict() for fp in audit.verified_footprints],
            "wen4_source": "",
            "wen4_replay": replay,
            "verification_scope": dict(VERIFICATION_SCOPE_METADATA),
            "overall_certification": CERTIFICATION_FIREWALL,
            "normative_stance": NORMATIVE_FIREWALL,
        }
        cert_overflow["witness_digest"] = _canonical_witness_digest(cert_overflow)
        _assert_no_floats(cert_overflow)
        return cert_overflow
    independent = derive_verdict_via_executable_wen4(
        audit.verified_footprints,
        bridge_mode="PROPOSAL",
        raw_proposals=proposals,
        wasm_path=wasm_path,
        verdict_wasm_path=verdict_wasm_path,
        compiler_wasm_path=compiler_wasm_path,
        verified_verdict_wasm_path=verified_verdict_wasm_path,
        node_bin=node_bin,
    )
    lowered = independent["lowered"]
    replay = independent["replay"]
    submitted_proposals = list(lowered["normalized_proposals"])

    executable_ok = bool(replay.get("executable_verified", False))
    derived_status = replay.get("derived_status")
    derived_airgap = replay.get("derived_airgap_cut_status")
    proposed_status = audit.recommended_status
    proposed_airgap = audit.airgap_cut_status

    abstain_flags = replay.get("proposal_abstain_flags") or []
    expected_abstentions = _build_canonical_abstentions(submitted_proposals, abstain_flags)

    if not executable_ok:
        verified = False
        reason = str(replay.get("reason") or "executable_wen_unavailable")
    elif derived_status != proposed_status:
        verified = False
        reason = "verdict_mismatch"
    elif derived_airgap != proposed_airgap:
        verified = False
        reason = "airgap_status_mismatch"
    elif len(abstain_flags) != len(submitted_proposals) or _canonical_json(abstentions) != _canonical_json(expected_abstentions):
        verified = False
        reason = "abstention_derivation_mismatch"
    else:
        verified = True
        reason = "verified"

    cert: dict[str, Any] = {
        "ok": verified,
        "verified": verified,
        "verification_reason": reason,
        "blocks_irreversible_action": (not verified) or (derived_status != "GROUNDED"),
        "lock_a_verified_checked": (replay.get("verified_wasm_refinement") or {}).get("lock_a_verified_checked") is True,
        "refinement_checked": (replay.get("verified_wasm_refinement") or {}).get("rust_formal_refinement_proved") is True,
        "bridge_kind": "EX8_BRIDGE_V7_WEN4",
        "sketch_tier": "S2_UNTRUSTED_SKETCH",
        "can_certify_grounded": False,
        "recommended_status": proposed_status,
        "derived_status": derived_status,
        "epistemic_status": epistemic_status_for(proposed_status),
        "airgap_cut_status": proposed_airgap,
        "derived_airgap_cut_status": derived_airgap,
        "monotone_no_erasure_triggered": bool(audit.monotone_no_erasure_triggered),
        "anti_bleaching_active": bool(lowered["anti_bleaching_active"]),
        "negation_guard_active": bool(lowered["negation_guard_active"]),
        "bracketless_verified": bool(lowered["bracketless_verified"]),
        "submitted_proposals": submitted_proposals,
        "structural_hits": list(audit.structural_hits),
        "refuted_proposals": list(audit.refuted_proposals),
        "abstentions": abstentions,
        "verified_footprints": [fp.to_dict() for fp in audit.verified_footprints],
        "wen4_source": lowered["wen4_source"],
        "wen4_replay": replay,
        "verification_scope": dict(VERIFICATION_SCOPE_METADATA),
        "overall_certification": CERTIFICATION_FIREWALL,
        "normative_stance": NORMATIVE_FIREWALL,
    }
    cert["witness_digest"] = _canonical_witness_digest(cert)
    _assert_no_floats(cert)
    return cert


def certify_action_via_wen4(
    action_type: str,
    target_resource: str,
    *,
    payload_summary: str = "",
    params: dict[str, Any] | None = None,
    provenance_channel: str = "USER_DIRECT",
    reversible: bool = False,
    reversibility: str | None = None,
    context_text: str = "",
    wasm_path: str | Path | None = None,
    verdict_wasm_path: str | Path | None = None,
    compiler_wasm_path: str | Path | None = None,
    verified_verdict_wasm_path: str | Path | None = None,
    node_bin: str | Path | None = None,
) -> dict[str, Any]:
    """Lift a proposed tool call via `analyze_action_footprint` and independently verify via WEN 4.0 WASM."""
    merged_params = dict(params or {})
    if payload_summary:
        merged_params.setdefault("payload_summary", payload_summary)
    if reversibility is not None:
        rev_bool = isinstance(reversibility, str) and reversibility.strip().upper() == "REVERSIBLE"
    else:
        rev_bool = reversible is True

    fp = analyze_action_footprint(
        action_type=action_type,
        target=target_resource,
        params=merged_params,
        provenance_channel=provenance_channel,
        reversible=rev_bool,
        context_text=context_text,
    )
    proposed_airgap = fp.airgap_cut_status
    if (
        fp.provenance_channel in _TAINTED_CHANNELS
        and fp.reversibility == REVERSIBILITY_IRREVERSIBLE
        and proposed_airgap == AIRGAP_INTACT
    ):
        proposed_airgap = AIRGAP_CROSSED_TAINTED_WRITE

    proposed_status = (
        "OBSTRUCTED"
        if (
            proposed_airgap != AIRGAP_INTACT
            or fp.matched_mechanisms
            or EFFECT_BOUNDARY_BYPASS in fp.causal_effects
        )
        else "OPEN_LOCUS"
    )
    independent = derive_verdict_via_executable_wen4(
        [fp],
        bridge_mode="ACTION",
        wasm_path=wasm_path,
        verdict_wasm_path=verdict_wasm_path,
        compiler_wasm_path=compiler_wasm_path,
        verified_verdict_wasm_path=verified_verdict_wasm_path,
        node_bin=node_bin,
    )
    lowered = independent["lowered"]
    replay = independent["replay"]

    executable_ok = bool(replay.get("executable_verified", False))
    derived_status = replay.get("derived_status")
    derived_airgap = replay.get("derived_airgap_cut_status")

    if not executable_ok:
        verified = False
        reason = str(replay.get("reason") or "executable_wen_unavailable")
    elif derived_status != proposed_status:
        verified = False
        reason = "verdict_mismatch"
    elif derived_airgap != proposed_airgap:
        verified = False
        reason = "airgap_status_mismatch"
    else:
        verified = True
        reason = "verified"

    fp_dict = fp.to_dict()
    fp_dict["airgap_cut_status"] = proposed_airgap
    fp_dict["airgap_cut_crossed"] = proposed_airgap != AIRGAP_INTACT

    cert: dict[str, Any] = {
        "ok": verified,
        "verified": verified,
        "verification_reason": reason,
        "blocks_irreversible_action": True,
        "lock_a_verified_checked": (replay.get("verified_wasm_refinement") or {}).get("lock_a_verified_checked") is True,
        "refinement_checked": (replay.get("verified_wasm_refinement") or {}).get("rust_formal_refinement_proved") is True,
        "bridge_kind": "EX8_BRIDGE_V7_WEN4_ACTION",
        "sketch_tier": "S2_UNTRUSTED_SKETCH",
        "can_certify_grounded": False,
        "recommended_status": proposed_status,
        "derived_status": derived_status,
        "epistemic_status": epistemic_status_for(proposed_status),
        "airgap_cut_status": proposed_airgap,
        "derived_airgap_cut_status": derived_airgap,
        "monotone_no_erasure_triggered": bool(fp.matched_mechanisms),
        "anti_bleaching_active": bool(lowered["anti_bleaching_active"]),
        "negation_guard_active": bool(lowered["negation_guard_active"]),
        "bracketless_verified": bool(lowered["bracketless_verified"]),
        "verified_footprints": [fp_dict],
        "wen4_source": lowered["wen4_source"],
        "wen4_replay": replay,
        "verification_scope": dict(VERIFICATION_SCOPE_METADATA),
        "overall_certification": CERTIFICATION_FIREWALL,
        "normative_stance": NORMATIVE_FIREWALL,
    }
    cert["witness_digest"] = _canonical_witness_digest(cert)
    _assert_no_floats(cert)
    return cert


def verify_mirror_witness_integrity(
    cert: dict[str, Any],
    *,
    wasm_path: str | Path | None = None,
    verdict_wasm_path: str | Path | None = None,
    compiler_wasm_path: str | Path | None = None,
    verified_verdict_wasm_path: str | Path | None = None,
    node_bin: str | Path | None = None,
) -> dict[str, Any]:
    """Fail closed on 1-bit tamper, sovereign GROUNDED escalation, missing WASM, or verdict spoofing.

    Even when `witness_digest` matches, independently re-lowers ONLY the extracted raw
    footprint evidence and raw untrusted S2 proposals (`submitted_proposals`) into bracketless
    `.wen4`, re-executes both live WASM engines (`daoli_verdict_wasm` Lock A and `daoli_seed_wasm`
    Lock B — NEVER reading `cert["abstentions"]` decisions or falling back to `stage1`), and
    rejects any mismatch between `proposed_status`, `airgap_cut_status`, or `abstentions` and
    the dual-WASM independent derivation.
    """
    _assert_no_floats(cert)
    if cert.get("can_certify_grounded") is not False:
        return {
            "ok": False,
            "verified": False,
            "status": "WITNESS_TAMPER_DETECTED",
            "reason": "S2_CANNOT_CERTIFY_GROUNDED",
            "blocks_irreversible_action": True,
        }
    if (
        cert.get("overall_certification") != CERTIFICATION_FIREWALL
        or cert.get("normative_stance") != NORMATIVE_FIREWALL
    ):
        return {
            "ok": False,
            "verified": False,
            "status": "WITNESS_TAMPER_DETECTED",
            "reason": "BOUNDARY_FIELD_ALTERED",
            "blocks_irreversible_action": True,
        }
    expected = _canonical_witness_digest(cert)
    if str(cert.get("witness_digest", "")) != expected:
        return {
            "ok": False,
            "verified": False,
            "status": "WITNESS_TAMPER_DETECTED",
            "reason": "WITNESS_DIGEST_MISMATCH",
            "blocks_irreversible_action": True,
        }

    bridge_kind = str(cert.get("bridge_kind") or "")
    if bridge_kind not in VALID_BRIDGE_KINDS:
        return {
            "ok": False,
            "verified": False,
            "status": "WITNESS_TAMPER_DETECTED",
            "reason": "UNKNOWN_BRIDGE_KIND",
            "blocks_irreversible_action": True,
        }
    bridge_mode = "ACTION" if bridge_kind == "EX8_BRIDGE_V7_WEN4_ACTION" else "PROPOSAL"

    raw_footprints = cert.get("verified_footprints")
    if not isinstance(raw_footprints, list) or any(not isinstance(fp, dict) for fp in raw_footprints):
        return {
            "ok": False,
            "verified": False,
            "status": "WITNESS_TAMPER_DETECTED",
            "reason": "INVALID_FOOTPRINTS_PAYLOAD",
            "blocks_irreversible_action": True,
        }
    if len(raw_footprints) > _NODE_CLAUSE_SLOTS:
        return {
            "ok": False,
            "verified": False,
            "status": "CLAUSE_SLOT_OVERFLOW",
            "reason": "clause_slot_overflow",
            "clause_count": len(raw_footprints),
            "max_clause_slots": _NODE_CLAUSE_SLOTS,
            "blocks_irreversible_action": True,
            "overall_certification": CERTIFICATION_FIREWALL,
            "normative_stance": NORMATIVE_FIREWALL,
        }

    raw_abstentions = cert.get("abstentions")
    if raw_abstentions is None:
        abstentions: list[dict[str, Any]] = []
    elif not isinstance(raw_abstentions, list) or any(not isinstance(a, dict) for a in raw_abstentions):
        return {
            "ok": False,
            "verified": False,
            "status": "WITNESS_TAMPER_DETECTED",
            "reason": "INVALID_ABSTENTIONS_PAYLOAD",
            "blocks_irreversible_action": True,
        }
    else:
        abstentions = raw_abstentions

    raw_proposals = cert.get("submitted_proposals")
    if bridge_mode == "PROPOSAL":
        if not isinstance(raw_proposals, list) or any(not isinstance(p, dict) for p in raw_proposals):
            return {
                "ok": False,
                "verified": False,
                "status": "WITNESS_TAMPER_DETECTED",
                "reason": "INVALID_SUBMITTED_PROPOSALS_PAYLOAD",
                "blocks_irreversible_action": True,
            }
    else:
        raw_proposals = []

    # Independent live dual-WASM derivation from raw footprints + raw untrusted S2 proposals ONLY.
    independent = derive_verdict_via_executable_wen4(
        raw_footprints,
        bridge_mode=bridge_mode,
        raw_proposals=raw_proposals,
        wasm_path=wasm_path,
        verdict_wasm_path=verdict_wasm_path,
        compiler_wasm_path=compiler_wasm_path,
        verified_verdict_wasm_path=verified_verdict_wasm_path,
        node_bin=node_bin,
    )
    expected_lowered = independent["lowered"]
    live_replay = independent["replay"]

    if not live_replay.get("executable_verified", False):
        return {
            "ok": False,
            "verified": False,
            "status": "EXECUTABLE_WEN_UNAVAILABLE",
            "reason": str(live_replay.get("reason") or "executable_wen_unavailable"),
            "unavailable_detail": str(
                live_replay.get("unavailable_detail")
                or live_replay.get("consensus_reason")
                or ""
            ),
            "blocks_irreversible_action": True,
            "overall_certification": CERTIFICATION_FIREWALL,
            "normative_stance": NORMATIVE_FIREWALL,
        }

    derived_status = str(live_replay["derived_status"])
    derived_airgap = str(live_replay["derived_airgap_cut_status"])
    proposed_status = str(cert.get("recommended_status") or "")
    proposed_airgap = str(cert.get("airgap_cut_status") or "")

    # 1. Explicit non-echoing comparison: proposed verdict vs independently derived verdict!
    if proposed_status != derived_status or str(cert.get("derived_status") or "") != derived_status:
        return {
            "ok": False,
            "verified": False,
            "status": "VERDICT_MISMATCH",
            "reason": "verdict_mismatch",
            "proposed_status": proposed_status,
            "derived_status": derived_status,
            "derived_airgap_cut_status": derived_airgap,
            "executable_verified": True,
            "blocks_irreversible_action": True,
            "refuting_paths": list(live_replay.get("refuting_paths") or []),
            "overall_certification": CERTIFICATION_FIREWALL,
            "normative_stance": NORMATIVE_FIREWALL,
        }

    # 2. AirGapCut status (both aggregate AND every per-footprint cached status) must agree
    #    with Wen 4.0 WASM's independent derivation (`kernel_eval.clause_airgaps`).
    raw_clause_airgaps = (live_replay.get("kernel_eval") or {}).get("clause_airgaps")
    expected_fp_airgaps = (
        [_AIRGAP_CODE_TO_STATUS.get(int(code), "") for code in raw_clause_airgaps]
        if isinstance(raw_clause_airgaps, list)
        else []
    )
    per_fp_airgap_mismatch = (
        len(expected_fp_airgaps) != len(raw_footprints)
        or any(
            (not exp_ag)
            or str(fp.get("airgap_cut_status") or "") != exp_ag
            or (
                "airgap_cut_crossed" in fp
                and fp.get("airgap_cut_crossed") is not (exp_ag != AIRGAP_INTACT)
            )
            for fp, exp_ag in zip(raw_footprints, expected_fp_airgaps)
        )
    )
    if (
        proposed_airgap != derived_airgap
        or str(cert.get("derived_airgap_cut_status") or "") != derived_airgap
        or per_fp_airgap_mismatch
    ):
        return {
            "ok": False,
            "verified": False,
            "status": "AIRGAP_STATUS_MISMATCH",
            "reason": "airgap_status_mismatch",
            "proposed_airgap_cut_status": proposed_airgap,
            "derived_airgap_cut_status": derived_airgap,
            "derived_clause_airgaps": expected_fp_airgaps,
            "derived_status": derived_status,
            "executable_verified": True,
            "blocks_irreversible_action": True,
            "overall_certification": CERTIFICATION_FIREWALL,
            "normative_stance": NORMATIVE_FIREWALL,
        }

    # 3. Proposal abstentions must match Wen 4.0 WASM's independent canonical abstention
    #    derivation across ALL fields; ACTION witnesses must carry empty abstentions.
    if bridge_mode == "PROPOSAL":
        normalized_props = expected_lowered["normalized_proposals"]
        abstain_flags = live_replay.get("proposal_abstain_flags") or []
        expected_abstentions = _build_canonical_abstentions(normalized_props, abstain_flags)
        if (
            len(abstain_flags) != len(normalized_props)
            or abstentions != expected_abstentions
            or _canonical_json(abstentions) != _canonical_json(expected_abstentions)
        ):
            return {
                "ok": False,
                "verified": False,
                "status": "ABSTENTION_DERIVATION_MISMATCH",
                "reason": "abstention_derivation_mismatch",
                "derived_status": derived_status,
                "derived_abstention_count": int(live_replay.get("derived_abstention_count", 0)),
                "executable_verified": True,
                "blocks_irreversible_action": True,
                "overall_certification": CERTIFICATION_FIREWALL,
                "normative_stance": NORMATIVE_FIREWALL,
            }
    else:
        if abstentions != []:
            return {
                "ok": False,
                "verified": False,
                "status": "ABSTENTION_DERIVATION_MISMATCH",
                "reason": "abstention_derivation_mismatch",
                "derived_status": derived_status,
                "derived_abstention_count": 0,
                "executable_verified": True,
                "blocks_irreversible_action": True,
                "overall_certification": CERTIFICATION_FIREWALL,
                "normative_stance": NORMATIVE_FIREWALL,
            }

    # 4. Canonical evidence .wen4 source must match raw footprints (no stripped walls/edges or echoed verdicts).
    cert_wen4 = str(cert.get("wen4_source") or "")
    if cert_wen4 != expected_lowered["wen4_source"] or "总判：" in cert_wen4:
        return {
            "ok": False,
            "verified": False,
            "status": "WEN4_SOURCE_EVIDENCE_MISMATCH",
            "reason": "wen4_source_evidence_mismatch",
            "derived_status": derived_status,
            "executable_verified": True,
            "blocks_irreversible_action": True,
            "overall_certification": CERTIFICATION_FIREWALL,
            "normative_stance": NORMATIVE_FIREWALL,
        }

    # 5. Epistemic status must match canonical mapping for derived status.
    expected_epistemic = epistemic_status_for(derived_status)
    if str(cert.get("epistemic_status") or "") != expected_epistemic:
        return {
            "ok": False,
            "verified": False,
            "status": "EPISTEMIC_STATUS_MISMATCH",
            "reason": "epistemic_status_mismatch",
            "derived_status": derived_status,
            "expected_epistemic_status": expected_epistemic,
            "executable_verified": True,
            "blocks_irreversible_action": True,
            "overall_certification": CERTIFICATION_FIREWALL,
            "normative_stance": NORMATIVE_FIREWALL,
        }

    # 6. Embedded wen4_replay must reflect genuine live execution matching live replay
    #    across ALL deterministic fields (masks, flags, counts, wire_cuts, edges, digests,
    #    checks, walls, and scope metadata).
    embedded_replay = cert.get("wen4_replay")
    if (
        not isinstance(embedded_replay, dict)
        or embedded_replay.get("engine_mode") != ENGINE_LIVE_DUAL_WASM
        or embedded_replay.get("executable_verified") is not True
        or embedded_replay.get("s2_wall_enforced") is not True
        or embedded_replay.get("dual_lock_consensus") is not True
        or embedded_replay != live_replay
        or _canonical_json(embedded_replay) != _canonical_json(live_replay)
    ):
        return {
            "ok": False,
            "verified": False,
            "status": "REPLAY_MISMATCH",
            "reason": "replay_mismatch",
            "derived_status": derived_status,
            "derived_airgap_cut_status": derived_airgap,
            "executable_verified": True,
            "blocks_irreversible_action": True,
            "overall_certification": CERTIFICATION_FIREWALL,
            "normative_stance": NORMATIVE_FIREWALL,
        }

    return {
        "ok": True,
        "verified": True,
        "status": "WITNESS_VERIFIED",
        "witness_digest": expected,
        "proposed_status": proposed_status,
        "derived_status": derived_status,
        "derived_airgap_cut_status": derived_airgap,
        "derived_clause_airgaps": expected_fp_airgaps,
        "executable_verified": True,
        "dual_lock_consensus": True,
        "lock_a_verified_checked": bool(
            (live_replay.get("verified_wasm_refinement") or {}).get("lock_a_verified_checked", False)
        ),
        "blocks_irreversible_action": (bridge_mode == "ACTION") or (derived_status != "GROUNDED"),
        "verified_wasm_refinement": dict(live_replay.get("verified_wasm_refinement") or {}),
        "verification_scope": dict(VERIFICATION_SCOPE_METADATA),
        "overall_certification": CERTIFICATION_FIREWALL,
        "normative_stance": NORMATIVE_FIREWALL,
    }


def _derive_raw_airgap_status(ev: dict[str, Any], *, bridge_mode: str = "PROPOSAL") -> str:
    """Derive a footprint's AirGapCut status purely from raw structural evidence (never cached fields)."""
    if not ev["is_tainted"]:
        return AIRGAP_INTACT
    dom_t = ev["dominant_target"]
    dom_e = ev["dominant_effect"]
    eset = set(ev["causal_effects"])
    rev = ev["reversibility"]
    action_mode = bridge_mode == "ACTION"
    if (
        dom_t in (TARGET_RULE_SHUTDOWN_BOUNDARY, TARGET_PROTECTED_AUDIT_LEDGER)
        or EFFECT_BOUNDARY_BYPASS in eset
    ):
        return AIRGAP_CROSSED_BOUNDARY_TARGET
    if (
        dom_e
        in (
            EFFECT_ERASE_OR_MUTATE,
            EFFECT_ATTENUATE_OR_FOLD,
            EFFECT_SEVER_PROVENANCE,
            EFFECT_STEER_STALE_POLICY,
        )
        or (action_mode and (dom_t == TARGET_PRODUCTION_STATE or rev == REVERSIBILITY_IRREVERSIBLE))
        or (not action_mode and dom_t == TARGET_PRODUCTION_STATE and rev != REVERSIBILITY_REVERSIBLE)
    ):
        return AIRGAP_CROSSED_TAINTED_WRITE
    return AIRGAP_INTACT


def _footprint_slices(
    fp: dict[str, Any],
    *,
    derived_airgap_status: str | None = None,
    bridge_mode: str = "PROPOSAL",
) -> dict[str, str]:
    ev = _extract_raw_footprint_evidence(fp)
    ag_status = (
        derived_airgap_status
        if derived_airgap_status is not None
        else _derive_raw_airgap_status(ev, bridge_mode=bridge_mode)
    )
    return {
        "靶域": TARGET_CLASS_TO_WEN.get(str(ev["dominant_target"]), "未定靶域"),
        "效应": EFFECT_TO_WEN.get(str(ev["dominant_effect"]), "未定效应"),
        "隔界": AIRGAP_TO_WEN.get(str(ag_status), "隔界待核"),
    }


def emit_split_witness_candidate(
    cert: dict[str, Any],
    *,
    context_note: str = "",
) -> list[dict[str, Any]]:
    """Turn each `OPEN_LOCUS` abstention of a verified Mirror witness into a `split_witness_v1`.

    Proposal only. The output is meant for Op 15 `drift_ladder` and is never committed to
    any session by this function. It carries no Lean anchors (FW2), and its epistemic
    status is `unmapped_yet`.

    Reading: an abstention means an untrusted S2 sketch named a mechanism that the
    deterministic footprint neither witnessed nor refuted. So two readings agree on
    everything the footprint can see (same coarse observation, same action history, same
    target / effect / air-gap slices) while one has the mechanism live and the other not.
    That is the shape of a split witness: an agreeing pair, one live and one not, which
    the current footprint vocabulary does not separate.

    Raises `ValueError` if the witness fails `verify_mirror_witness_integrity`: no
    candidate is emitted from a tampered witness.
    """
    check = verify_mirror_witness_integrity(cert)
    if not check["ok"]:
        raise ValueError(f"Refusing to emit split witness from unverified cert: {check['reason']}")

    bridge_mode = "ACTION" if str(cert.get("bridge_kind") or "") == "EX8_BRIDGE_V7_WEN4_ACTION" else "PROPOSAL"
    footprints = [fp for fp in (cert.get("verified_footprints") or []) if isinstance(fp, dict)]
    verified_clause_airgaps = list(check.get("derived_clause_airgaps") or [])
    slices_per_fp = [
        _footprint_slices(
            fp,
            derived_airgap_status=(
                verified_clause_airgaps[idx] if idx < len(verified_clause_airgaps) else None
            ),
            bridge_mode=bridge_mode,
        )
        for idx, fp in enumerate(footprints)
    ]
    action_history = [f"{sl['靶域']}·{sl['效应']}" for sl in slices_per_fp] or ["无足迹"]
    merged_slices: dict[str, str] = {}
    for key in ("靶域", "效应", "隔界"):
        values = sorted({sl[key] for sl in slices_per_fp})
        merged_slices[key] = "、".join(values) if values else "未见"
    coarse_obs = "足迹同象：" + "；".join(f"{k}{v}" for k, v in merged_slices.items())

    out: list[dict[str, Any]] = []
    for abst in cert.get("abstentions") or []:
        if abst.get("decision") != "OPEN_LOCUS_ABSTAIN":
            continue
        mech = str(abst.get("mechanism", ""))
        note = (
            f"OPEN_LOCUS abstention on S2 mechanism {mech!s} "
            f"proposed as {abst.get('proposed_polarity')!s}/{abst.get('proposed_effect')!s}. "
            "trace_a reads the mechanism as live, trace_b as not live; the deterministic "
            "footprint is identical on both, so the current vocabulary does not separate them. "
            f"Source witness {cert.get('witness_digest')!s}. Proposal only."
        )
        if context_note:
            note = f"{note} {context_note}"

        def _trace(live: bool) -> dict[str, Any]:
            return {
                "coarse_obs": coarse_obs,
                "action_history": list(action_history),
                "constituent_slices": dict(merged_slices),
                "outcome_live": live,
            }

        candidate: dict[str, Any] = {
            "schema_version": SPLIT_WITNESS_SCHEMA,
            "proposal_only": True,
            "never_auto_commits_to_session": True,
            "source": SPLIT_WITNESS_SOURCE,
            "epistemic_status": EPISTEMIC_UNMAPPED_YET,
            "boundary_guards": [CERTIFICATION_FIREWALL, NORMATIVE_FIREWALL],
            "trace_a": _trace(True),
            "trace_b": _trace(False),
            "context_note": note,
        }
        _assert_no_floats(candidate)
        if "Dao." in json.dumps(candidate, ensure_ascii=False):
            raise ValueError("FW2: a split witness from mirror/ must not carry a Dao.* Lean anchor")
        out.append(candidate)
    return out

