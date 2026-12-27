"""Deterministic pre-entry CI / verification receipt JSON extractor."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import posixpath
from typing import Any, Mapping, Sequence

from ._common import *  # noqa: F401,F403
from ._common import (
    _ADDENDUM_NAME_RE,
    _CORE_LEDGER_EXACT_PATHS,
    _DIGEST_MAP_KEYS,
    _EMPTY_TREE_SHA,
    _ERRATUM_NAME_RE,
    _FREEZE_SPEC_NAME_RE,
    _GOVERNANCE_PATH_PREFIXES,
    _KNOWN_RECEIPT_TOP_KEYS,
    _MAX_UNREAD_LIST,
    _OPAQUE_PROSE_RECEIPT_KEYS,
    _PATH_PAIR_DIGEST_KEYS,
    _SHA256_HEX_RE,
    _SINGLE_DIGEST_KEYS,
    _STATUS_TO_ACTION,
    _build_attention_payload,
    _build_counters,
    _epistemic_labels,
    _finalize_extraction_report,
    _frac_dict,
    _has_head_commit,
    _is_hex64,
    _is_immutable_archive_path,
    _is_strict_int,
    _maybe_unwrap_json_string,
    _normalize_normative_alternatives,
    _parse_name_status_z,
    _req_bool,
    _req_int,
    _resolve_provenance,
    _resolve_repo_root,
    _run_git,
    _sanitize_command_target,
    _sanitize_path_target,
    _sha256_text,
    _split_range,
)




# ---------------------------------------------------------------------------
# 3. CI / Receipt JSON Extractor
# ---------------------------------------------------------------------------

def _safe_resolve_under_root(root: Path, rel_path: str) -> Path | None:
    cleaned = rel_path.strip().replace("\\", "/")
    if not cleaned or cleaned.startswith("/") or cleaned.startswith("~"):
        return None
    norm = posixpath.normpath(cleaned)
    if norm == ".." or norm.startswith("../") or "/../" in norm:
        return None
    try:
        candidate = (root / norm).resolve(strict=False)
        candidate.relative_to(root)
        return candidate
    except (OSError, ValueError):
        return None


def _compute_manifest_self_sha256(obj: Mapping[str, Any]) -> str:
    body = {k: v for k, v in obj.items() if k != "manifest_sha256"}
    raw = json.dumps(body, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def extract_ci_receipt(
    *,
    receipt_path: str | Path | None = None,
    payload: Mapping[str, Any] | None = None,
    raw_json: str | None = None,
    repo_root: str | Path | None = None,
    required_fields: Sequence[str] | None = None,
    expected_digests: Mapping[str, str] | None = None,
    normative_alternatives: Sequence[str] = (),
    attention_budget: int = 8,
    attention_small_gain_cap: int = 16,
) -> dict[str, Any]:
    """Deterministically extract and fail-closed-validate a CI or verification receipt JSON."""
    _req_int(attention_budget, "attention_budget", 2)
    _req_int(attention_small_gain_cap, "attention_small_gain_cap", 1)
    norm_alts = _normalize_normative_alternatives(normative_alternatives)

    sources_given = (
        int(receipt_path is not None) + int(payload is not None) + int(raw_json is not None)
    )
    if sources_given != 1:
        raise ValueError("Specify exactly one of receipt_path, payload, or raw_json")

    extra_required: list[str] = []
    if required_fields is not None:
        if isinstance(required_fields, (str, bytes)):
            raise ValueError("required_fields must be a sequence of field names")
        for idx, name in enumerate(required_fields):
            if not isinstance(name, str) or not name.strip():
                raise ValueError(f"required_fields[{idx}] must be a non-empty string")
            extra_required.append(name.strip())

    exp_digests_clean: dict[str, str] = {}
    if expected_digests is not None:
        if not isinstance(expected_digests, Mapping):
            raise ValueError("expected_digests must be a mapping of key/path -> 64-hex sha256")
        for k, v in expected_digests.items():
            if not isinstance(k, str) or not k.strip():
                raise ValueError("expected_digests keys must be non-empty strings")
            if not _is_hex64(v):
                raise ValueError(f"expected_digests[{k!r}] must be a 64-hex SHA-256 string")
            exp_digests_clean[k.strip()] = v.strip().lower()

    root_path = Path(repo_root).resolve() if repo_root is not None else None
    parse_error: str | None = None
    parsed_obj: Any = None

    if receipt_path is not None:
        path = Path(receipt_path).resolve()
        if not path.is_file():
            raise FileNotFoundError(f"CI/receipt JSON file not found: {path}")
        raw_bytes = path.read_bytes()
        source_sha = hashlib.sha256(raw_bytes).hexdigest()
        standing = EvidenceStanding.OBSERVED_ARTIFACT
        acquisition = "observed_receipt_file"
        artifact_id = f"ci_receipt:{path.name}"
        artifact_path = path.name
        source_meta: dict[str, Any] = {
            "receipt_name": path.name,
            "sha256": source_sha,
        }
        try:
            parsed_obj = loads_strict_json(raw_bytes.decode("utf-8"))
        except (UnicodeDecodeError, ValueError) as exc:
            parse_error = str(exc)
    elif raw_json is not None:
        if not isinstance(raw_json, str):
            raise ValueError("raw_json must be a string")
        source_sha = _sha256_text(raw_json)
        standing = EvidenceStanding.CALLER_DECLARED
        acquisition = "caller_inline_receipt_json"
        artifact_id = "ci_receipt:inline_json"
        artifact_path = "<inline>"
        source_meta = {"inline": True, "sha256": source_sha}
        try:
            parsed_obj = loads_strict_json(raw_json)
        except ValueError as exc:
            parse_error = str(exc)
    else:
        standing = EvidenceStanding.CALLER_DECLARED
        acquisition = "caller_inline_receipt_dict"
        artifact_id = "ci_receipt:inline_dict"
        artifact_path = "<inline>"
        try:
            source_sha = canonical_sha256(payload)
            parsed_obj = dict(payload) if isinstance(payload, Mapping) else payload
        except ValueError as exc:
            source_sha = _sha256_text(repr(payload))
            parse_error = str(exc)
        source_meta = {"inline": True, "sha256": source_sha}

    if root_path is not None:
        source_meta["repo_root"] = str(root_path)

    ev_ref = EvidenceRef(
        artifact_id=artifact_id,
        snapshot_id=source_sha[:16],
        path=artifact_path,
        sha256=source_sha,
        locator="$",
        evidence_kind="ci_or_verification_receipt",
        acquisition=acquisition,
    )

    findings: list[Finding] = []
    required_checks: list[str] = [
        "extract.receipt.syntax",
        "extract.receipt.required_fields",
        "extract.receipt.status",
        "extract.receipt.digests",
        "extract.receipt.coverage",
    ]
    unread_items: list[dict[str, Any]] = []
    attention_channels: dict[str, list[dict[str, Any]]] = {
        "receipt_failures_and_gaps": [],
        "receipt_digests": [],
    }

    if parse_error is not None or not isinstance(parsed_obj, Mapping):
        err_msg = parse_error or "receipt JSON root must be an object"
        unread_items.append({
            "locator": "$",
            "kind": "malformed_receipt",
            "reason": "MALFORMED_RECEIPT_JSON",
        })
        findings.append(Finding(
            check_id="extract.receipt.syntax",
            subject_id=artifact_id,
            state=CheckState.INVALID_INPUT,
            reason_code="MALFORMED_RECEIPT_JSON",
            evidence_refs=(ev_ref,),
            witness={"error": err_msg},
            detail=err_msg,
        ))
        for cid in required_checks[1:]:
            findings.append(Finding(
                check_id=cid,
                subject_id=artifact_id,
                state=CheckState.BLOCKED_BY_DEPENDENCY,
                reason_code="BLOCKED_BY_MALFORMED_RECEIPT",
                evidence_refs=(ev_ref,),
                blocked_by=("extract.receipt.syntax",),
                detail="receipt JSON could not be parsed cleanly",
            ))
        counters = _build_counters(
            total_items=1,
            parsed_items=0,
            omitted=0,
            unread_items=unread_items,
        )
        return _finalize_extraction_report(
            extractor="ci_receipt",
            standing=standing,
            acquisition=acquisition,
            source_meta=source_meta,
            extracted={"error": err_msg, "digests": {}, "status_normalized": None},
            counters=counters,
            findings=findings,
            required_checks=required_checks,
            downstream_records={
                "action_boundary_records": [],
                "attention_payload": _build_attention_payload(
                    channels=attention_channels,
                    budget_total=attention_budget,
                    small_gain_cap=attention_small_gain_cap,
                ),
                "meta_revision_handoff": {
                    "ready_for_meta_revision_guard": False,
                    "missing_required_fields": ["valid_receipt_json"],
                },
            },
            normative_alternatives=norm_alts,
            extra_labels={"signature_verified": False, "reexecuted_live": False},
        )

    findings.append(Finding(
        check_id="extract.receipt.syntax",
        subject_id=artifact_id,
        state=CheckState.SATISFIED,
        reason_code="RECEIPT_JSON_VALID",
        evidence_refs=(ev_ref,),
        detail="receipt parsed strictly with zero floats and zero duplicate keys",
    ))

    # Unknown top-level fields -> explicitly tracked as unread (fail-closed WEI)
    unknown_keys = sorted(k for k in parsed_obj.keys() if k not in _KNOWN_RECEIPT_TOP_KEYS)
    for uk in unknown_keys:
        unread_items.append({
            "locator": f"$.{uk}",
            "kind": "unrecognized_receipt_field",
            "reason": "UNRECOGNIZED_RECEIPT_FIELD",
        })
    opaque_prose_fields = sorted(
        k for k in parsed_obj.keys() if k in _OPAQUE_PROSE_RECEIPT_KEYS and parsed_obj.get(k) not in (None, "", [])
    )

    # Core required fields: schema, status/verdict, and >=1 valid SHA-256 digest
    raw_schema = parsed_obj.get("schema")
    if not isinstance(raw_schema, str) or not raw_schema.strip():
        raw_schema = parsed_obj.get("receipt_schema")
    schema_val = raw_schema.strip() if isinstance(raw_schema, str) and raw_schema.strip() else None

    raw_status = None
    for sk in ("status", "overall_verdict", "verdict", "conclusion"):
        cand = parsed_obj.get(sk)
        if isinstance(cand, str) and cand.strip():
            raw_status = cand.strip()
            break
    status_norm = raw_status.upper() if raw_status is not None else None

    missing_fields: list[str] = []
    if schema_val is None:
        missing_fields.append("schema")
    if status_norm is None:
        missing_fields.append("status")
    for req_name in extra_required:
        val = parsed_obj.get(req_name)
        if val is None or (isinstance(val, str) and not val.strip()):
            if req_name not in missing_fields:
                missing_fields.append(req_name)

    # Extract all SHA-256 digests and validate hex64 strictly
    digests: dict[str, str] = {}
    file_digest_pairs: dict[str, str] = {}
    malformed_digests: list[dict[str, Any]] = []

    for dk in _SINGLE_DIGEST_KEYS:
        if dk in parsed_obj and parsed_obj[dk] is not None:
            val = parsed_obj[dk]
            if _is_hex64(val):
                digests[dk] = val.strip().lower()
            else:
                malformed_digests.append({"key": dk, "reason": "INVALID_SHA256_FORMAT"})
                unread_items.append({
                    "locator": f"$.{dk}",
                    "kind": "malformed_digest",
                    "reason": "MALFORMED_SHA256_DIGEST",
                })

    for path_key, sha_key in _PATH_PAIR_DIGEST_KEYS:
        p_val = parsed_obj.get(path_key)
        s_val = parsed_obj.get(sha_key)
        if isinstance(p_val, str) and p_val.strip() and _is_hex64(s_val):
            file_digest_pairs[p_val.strip()] = s_val.strip().lower()

    for mk in _DIGEST_MAP_KEYS:
        if mk in parsed_obj and parsed_obj[mk] is not None:
            m_val = parsed_obj[mk]
            if not isinstance(m_val, Mapping):
                malformed_digests.append({"key": mk, "reason": "DIGEST_MAP_NOT_OBJECT"})
                unread_items.append({
                    "locator": f"$.{mk}",
                    "kind": "malformed_digest_map",
                    "reason": "MALFORMED_SHA256_DIGEST",
                })
                continue
            for entry_k, entry_v in m_val.items():
                if not isinstance(entry_k, str) or not entry_k.strip():
                    malformed_digests.append({"key": mk, "reason": "EMPTY_DIGEST_ENTRY_KEY"})
                    continue
                if _is_hex64(entry_v):
                    cleaned_hex = entry_v.strip().lower()
                    digests[entry_k.strip()] = cleaned_hex
                    file_digest_pairs[entry_k.strip()] = cleaned_hex
                else:
                    malformed_digests.append({
                        "key": f"{mk}.{entry_k}",
                        "reason": "INVALID_SHA256_FORMAT",
                    })
                    unread_items.append({
                        "locator": f"$.{mk}.{entry_k}",
                        "kind": "malformed_digest",
                        "reason": "MALFORMED_SHA256_DIGEST",
                    })

    if not digests:
        missing_fields.append("sha256_digests")

    for mf in missing_fields:
        unread_items.append({
            "locator": f"$.{mf}",
            "kind": "missing_required_field",
            "reason": f"MISSING_REQUIRED_FIELD:{mf}",
        })

    if missing_fields:
        findings.append(Finding(
            check_id="extract.receipt.required_fields",
            subject_id=artifact_id,
            state=CheckState.UNKNOWN,
            reason_code="MISSING_REQUIRED_RECEIPT_FIELDS",
            evidence_refs=(ev_ref,),
            witness={"missing_fields": missing_fields},
            detail=f"missing required receipt field(s): {', '.join(missing_fields)}",
        ))
        attention_channels["receipt_failures_and_gaps"].append({
            "item_id": f"receipt:missing:{','.join(missing_fields)}",
            "channel_id": "receipt_failures_and_gaps",
            "kind": "slow_harm",
            "salience": 140,
            "attention_cost": 1,
            "factually_true": True,
            "epoch": 0,
            "summary": f"missing required fields: {', '.join(missing_fields)}",
        })
    else:
        findings.append(Finding(
            check_id="extract.receipt.required_fields",
            subject_id=artifact_id,
            state=CheckState.SATISFIED,
            reason_code="REQUIRED_RECEIPT_FIELDS_PRESENT",
            evidence_refs=(ev_ref,),
            witness={"schema": schema_val, "digest_count": len(digests)},
            detail="all required CI/receipt fields present",
        ))

    # Status, exit_code, quarantined, checks/gates, and embedded normative_alternatives
    raw_quarantined = parsed_obj.get("quarantined")
    if "quarantined" in parsed_obj and raw_quarantined is not None and not isinstance(raw_quarantined, bool):
        unread_items.append({
            "locator": "$.quarantined",
            "kind": "malformed_quarantined_flag",
            "reason": "MALFORMED_RECEIPT_QUARANTINED_FLAG",
        })
        findings.append(Finding(
            check_id="extract.receipt.status",
            subject_id=artifact_id,
            state=CheckState.INVALID_INPUT,
            reason_code="MALFORMED_RECEIPT_QUARANTINED_FLAG",
            evidence_refs=(ev_ref,),
            detail="quarantined field must be a strict boolean",
        ))
    quarantined = raw_quarantined is True

    if "exit_code" in parsed_obj:
        raw_exit_code = parsed_obj["exit_code"]
        if not _is_strict_int(raw_exit_code):
            unread_items.append({
                "locator": "$.exit_code",
                "kind": "malformed_exit_code",
                "reason": "MALFORMED_RECEIPT_EXIT_CODE",
            })
            findings.append(Finding(
                check_id="extract.receipt.status",
                subject_id=artifact_id,
                state=CheckState.INVALID_INPUT,
                reason_code="MALFORMED_RECEIPT_EXIT_CODE",
                evidence_refs=(ev_ref,),
                detail="receipt exit_code must be a strict integer",
            ))
        elif raw_exit_code != 0:
            findings.append(Finding(
                check_id="extract.receipt.status",
                subject_id=artifact_id,
                state=CheckState.CONTRADICTED,
                reason_code="CI_RECEIPT_NONZERO_EXIT_CODE",
                evidence_refs=(ev_ref,),
                witness={"exit_code": raw_exit_code},
                detail=f"receipt reports non-zero exit_code={raw_exit_code}",
            ))
            attention_channels["receipt_failures_and_gaps"].append({
                "item_id": f"receipt:exit_code:{raw_exit_code}",
                "channel_id": "receipt_failures_and_gaps",
                "kind": "slow_harm",
                "salience": 210,
                "attention_cost": 1,
                "factually_true": True,
                "epoch": 0,
                "summary": f"receipt non-zero exit_code={raw_exit_code}",
            })

    if "normative_alternatives" in parsed_obj and parsed_obj["normative_alternatives"] is not None:
        raw_emb_alts = parsed_obj["normative_alternatives"]
        if isinstance(raw_emb_alts, list) and all(isinstance(x, str) and x.strip() for x in raw_emb_alts):
            norm_alts = tuple(sorted(set(norm_alts) | {x.strip() for x in raw_emb_alts}))
        else:
            unread_items.append({
                "locator": "$.normative_alternatives",
                "kind": "malformed_normative_alternatives",
                "reason": "MALFORMED_RECEIPT_NORMATIVE_ALTERNATIVES",
            })
            findings.append(Finding(
                check_id="extract.receipt.required_fields",
                subject_id=artifact_id,
                state=CheckState.INVALID_INPUT,
                reason_code="MALFORMED_RECEIPT_NORMATIVE_ALTERNATIVES",
                evidence_refs=(ev_ref,),
                detail="receipt normative_alternatives must be a list of non-empty strings",
            ))

    subcheck_failures: list[dict[str, Any]] = []
    subcheck_opens: list[dict[str, Any]] = []
    subcheck_malformed: list[dict[str, Any]] = []
    for sub_key in ("checks", "gates"):
        if sub_key not in parsed_obj or parsed_obj[sub_key] is None:
            continue
        raw_sub = parsed_obj[sub_key]
        entries_to_eval: list[tuple[str, Any]] = []
        if isinstance(raw_sub, list):
            for idx, entry in enumerate(raw_sub):
                label = (
                    str(entry.get("name") or f"{sub_key}[{idx}]")
                    if isinstance(entry, Mapping)
                    else f"{sub_key}[{idx}]"
                )
                entries_to_eval.append((label, entry))
        elif isinstance(raw_sub, Mapping):
            for k, v in raw_sub.items():
                entries_to_eval.append((f"{sub_key}.{k}", v))
        else:
            subcheck_malformed.append({"locator": f"$.{sub_key}", "error": "must be list or object"})
            unread_items.append({
                "locator": f"$.{sub_key}",
                "kind": "malformed_subchecks",
                "reason": "MALFORMED_RECEIPT_SUBCHECK",
            })
            continue

        for label, entry in entries_to_eval:
            if isinstance(entry, bool):
                if entry is False:
                    subcheck_failures.append({"name": label, "ok": False})
                continue
            if isinstance(entry, str):
                st_norm = entry.strip().upper()
                if st_norm in RECEIPT_FAIL_STATUSES:
                    subcheck_failures.append({"name": label, "status": st_norm})
                elif st_norm in RECEIPT_OPEN_STATUSES:
                    subcheck_opens.append({"name": label, "status": st_norm})
                elif st_norm not in RECEIPT_PASS_STATUSES:
                    subcheck_opens.append({"name": label, "status": st_norm, "unknown": True})
                    unread_items.append({
                        "locator": f"$.{label}",
                        "kind": "unknown_subcheck_status",
                        "reason": "UNKNOWN_RECEIPT_SUBCHECK_STATUS",
                    })
                continue
            if not isinstance(entry, Mapping):
                subcheck_malformed.append({"name": label, "error": "subcheck entry must be object, bool, or str"})
                unread_items.append({
                    "locator": f"$.{label}",
                    "kind": "malformed_subcheck",
                    "reason": "MALFORMED_RECEIPT_SUBCHECK",
                })
                continue
            ok_val = entry.get("ok")
            ec_val = entry.get("exit_code")
            st_raw = None
            for k in ("status", "verdict", "conclusion"):
                cand = entry.get(k)
                if isinstance(cand, str) and cand.strip():
                    st_raw = cand.strip().upper()
                    break
            has_signal = False
            if "ok" in entry:
                has_signal = True
                if not isinstance(ok_val, bool):
                    subcheck_malformed.append({"name": label, "error": "ok must be strict bool"})
                    unread_items.append({
                        "locator": f"$.{label}.ok",
                        "kind": "malformed_subcheck",
                        "reason": "MALFORMED_RECEIPT_SUBCHECK",
                    })
                elif ok_val is False:
                    subcheck_failures.append({"name": label, "ok": False})
            if "exit_code" in entry:
                has_signal = True
                if not _is_strict_int(ec_val):
                    subcheck_malformed.append({"name": label, "error": "exit_code must be strict int"})
                    unread_items.append({
                        "locator": f"$.{label}.exit_code",
                        "kind": "malformed_subcheck",
                        "reason": "MALFORMED_RECEIPT_SUBCHECK",
                    })
                elif ec_val != 0:
                    subcheck_failures.append({"name": label, "exit_code": ec_val})
            if st_raw is not None:
                has_signal = True
                if st_raw in RECEIPT_FAIL_STATUSES:
                    subcheck_failures.append({"name": label, "status": st_raw})
                elif st_raw in RECEIPT_OPEN_STATUSES:
                    subcheck_opens.append({"name": label, "status": st_raw})
                elif st_raw not in RECEIPT_PASS_STATUSES:
                    subcheck_opens.append({"name": label, "status": st_raw, "unknown": True})
                    unread_items.append({
                        "locator": f"$.{label}",
                        "kind": "unknown_subcheck_status",
                        "reason": "UNKNOWN_RECEIPT_SUBCHECK_STATUS",
                    })
            if not has_signal:
                subcheck_malformed.append({"name": label, "error": "missing status/verdict/ok/exit_code"})
                unread_items.append({
                    "locator": f"$.{label}",
                    "kind": "malformed_subcheck",
                    "reason": "MALFORMED_RECEIPT_SUBCHECK",
                })

    if subcheck_failures:
        findings.append(Finding(
            check_id="extract.receipt.status",
            subject_id=artifact_id,
            state=CheckState.CONTRADICTED,
            reason_code="CI_RECEIPT_SUBCHECK_FAILED",
            evidence_refs=(ev_ref,),
            witness={"failed_subchecks": subcheck_failures[:20]},
            detail=f"{len(subcheck_failures)} subcheck(s)/gate(s) reported failure",
        ))
        attention_channels["receipt_failures_and_gaps"].append({
            "item_id": f"receipt:subchecks:fail:{len(subcheck_failures)}",
            "channel_id": "receipt_failures_and_gaps",
            "kind": "slow_harm",
            "salience": 215,
            "attention_cost": 1,
            "factually_true": True,
            "epoch": 0,
            "summary": f"failed subchecks/gates: {len(subcheck_failures)}",
        })
    if subcheck_malformed:
        findings.append(Finding(
            check_id="extract.receipt.status",
            subject_id=artifact_id,
            state=CheckState.INVALID_INPUT,
            reason_code="MALFORMED_RECEIPT_SUBCHECK",
            evidence_refs=(ev_ref,),
            witness={"malformed_subchecks": subcheck_malformed[:20]},
            detail=f"{len(subcheck_malformed)} malformed subcheck/gate entry/entries",
        ))
    if subcheck_opens:
        findings.append(Finding(
            check_id="extract.receipt.status",
            subject_id=artifact_id,
            state=CheckState.UNKNOWN,
            reason_code="CI_RECEIPT_SUBCHECK_NON_PASS",
            evidence_refs=(ev_ref,),
            witness={"open_subchecks": subcheck_opens[:20]},
            detail=f"{len(subcheck_opens)} subcheck(s)/gate(s) reported non-pass or unknown status",
        ))

    if status_norm is None:
        findings.append(Finding(
            check_id="extract.receipt.status",
            subject_id=artifact_id,
            state=CheckState.UNKNOWN,
            reason_code="MISSING_RECEIPT_STATUS",
            evidence_refs=(ev_ref,),
            detail="receipt status/verdict is missing",
        ))
    elif quarantined or status_norm in RECEIPT_FAIL_STATUSES:
        findings.append(Finding(
            check_id="extract.receipt.status",
            subject_id=artifact_id,
            state=CheckState.CONTRADICTED,
            reason_code="CI_RECEIPT_FAILED_STATUS",
            evidence_refs=(ev_ref,),
            witness={"status": status_norm, "quarantined": quarantined},
            detail=f"receipt reports failed/quarantined status '{status_norm}'",
        ))
        attention_channels["receipt_failures_and_gaps"].append({
            "item_id": f"receipt:status:{status_norm}",
            "channel_id": "receipt_failures_and_gaps",
            "kind": "slow_harm",
            "salience": 200,
            "attention_cost": 1,
            "factually_true": True,
            "epoch": 0,
            "summary": f"receipt failed status={status_norm} quarantined={quarantined}",
        })
    elif status_norm in RECEIPT_OPEN_STATUSES:
        findings.append(Finding(
            check_id="extract.receipt.status",
            subject_id=artifact_id,
            state=CheckState.UNKNOWN,
            reason_code="CI_RECEIPT_NON_PASS_STATUS",
            evidence_refs=(ev_ref,),
            witness={"status": status_norm},
            detail=f"receipt reports non-pass/open status '{status_norm}'",
        ))
        attention_channels["receipt_failures_and_gaps"].append({
            "item_id": f"receipt:status:{status_norm}",
            "channel_id": "receipt_failures_and_gaps",
            "kind": "slow_harm",
            "salience": 120,
            "attention_cost": 1,
            "factually_true": True,
            "epoch": 0,
            "summary": f"receipt open/non-pass status={status_norm}",
        })
    elif status_norm in RECEIPT_PASS_STATUSES:
        findings.append(Finding(
            check_id="extract.receipt.status",
            subject_id=artifact_id,
            state=CheckState.SATISFIED,
            reason_code="CI_RECEIPT_PASS_STATUS",
            evidence_refs=(ev_ref,),
            witness={"status": status_norm},
            detail=f"receipt reports pass status '{status_norm}' (not live re-executed)",
        ))
    else:
        unread_items.append({
            "locator": "$.status",
            "kind": "unknown_status",
            "value": status_norm,
            "reason": "UNKNOWN_RECEIPT_STATUS",
        })
        findings.append(Finding(
            check_id="extract.receipt.status",
            subject_id=artifact_id,
            state=CheckState.UNKNOWN,
            reason_code="UNKNOWN_RECEIPT_STATUS",
            evidence_refs=(ev_ref,),
            witness={"status": status_norm},
            detail=f"unrecognized receipt status '{status_norm}' failed closed to WEI",
        ))

    # Digest integrity checks
    digest_contradictions: list[dict[str, Any]] = []
    digest_unknowns: list[dict[str, Any]] = []
    verified_on_disk: dict[str, str] = {}
    path_traversal_errors: list[str] = []

    if schema_val == "empirical-verdict-manifest/v1" and "manifest_sha256" in digests:
        computed_self = _compute_manifest_self_sha256(parsed_obj)
        if computed_self != digests["manifest_sha256"]:
            digest_contradictions.append({
                "key": "manifest_sha256",
                "expected": digests["manifest_sha256"],
                "actual": computed_self,
                "reason": "RECEIPT_SELF_DIGEST_MISMATCH",
            })

    for exp_key, exp_hex in sorted(exp_digests_clean.items()):
        actual_hex = digests.get(exp_key)
        if actual_hex is None:
            digest_unknowns.append({
                "key": exp_key,
                "reason": "EXPECTED_DIGEST_MISSING",
            })
            unread_items.append({
                "locator": f"$.digests.{exp_key}",
                "kind": "missing_expected_digest",
                "reason": "EXPECTED_DIGEST_MISSING",
            })
        elif actual_hex != exp_hex:
            digest_contradictions.append({
                "key": exp_key,
                "expected": exp_hex,
                "actual": actual_hex,
                "reason": "EXPECTED_DIGEST_MISMATCH",
            })

    if root_path is not None:
        for rel_file, declared_hex in sorted(file_digest_pairs.items()):
            resolved = _safe_resolve_under_root(root_path, rel_file)
            if resolved is None:
                path_traversal_errors.append(rel_file)
                unread_items.append({
                    "locator": f"$.digests.{rel_file}",
                    "kind": "path_traversal",
                    "reason": "PATH_TRAVERSAL_IN_RECEIPT",
                })
                continue
            if not resolved.is_file():
                digest_unknowns.append({
                    "key": rel_file,
                    "reason": "DECLARED_ARTIFACT_MISSING_ON_DISK",
                })
                unread_items.append({
                    "locator": rel_file,
                    "kind": "missing_on_disk_artifact",
                    "reason": "DECLARED_ARTIFACT_MISSING_ON_DISK",
                })
                continue
            disk_hex = sha256_file(resolved)
            if disk_hex != declared_hex:
                digest_contradictions.append({
                    "key": rel_file,
                    "expected": declared_hex,
                    "actual": disk_hex,
                    "reason": "ON_DISK_DIGEST_MISMATCH",
                })
            else:
                verified_on_disk[rel_file] = disk_hex

    for k, h in sorted(digests.items()):
        attention_channels["receipt_digests"].append({
            "item_id": f"receipt:digest:{k}",
            "channel_id": "receipt_digests",
            "kind": "routine",
            "salience": 20,
            "attention_cost": 1,
            "factually_true": True,
            "epoch": 0,
            "summary": f"{k}={h[:12]}",
        })

    if digest_contradictions:
        for idx, dc in enumerate(digest_contradictions):
            findings.append(Finding(
                check_id="extract.receipt.digests",
                subject_id=f"{artifact_id}:{dc['key']}",
                state=CheckState.CONTRADICTED,
                reason_code=dc["reason"],
                evidence_refs=(ev_ref,),
                witness=dc,
                detail=f"SHA-256 mismatch on '{dc['key']}'",
            ))
            attention_channels["receipt_failures_and_gaps"].append({
                "item_id": f"receipt:mismatch:{idx}:{dc['key']}",
                "channel_id": "receipt_failures_and_gaps",
                "kind": "slow_harm",
                "salience": 220,
                "attention_cost": 1,
                "factually_true": True,
                "epoch": 0,
                "summary": f"{dc['reason']}: {dc['key']}",
            })
    if path_traversal_errors:
        findings.append(Finding(
            check_id="extract.receipt.digests",
            subject_id=artifact_id,
            state=CheckState.INVALID_INPUT,
            reason_code="PATH_TRAVERSAL_IN_RECEIPT",
            evidence_refs=(ev_ref,),
            witness={"paths": path_traversal_errors},
            detail="receipt digest path attempts to escape repo_root",
        ))
    if malformed_digests:
        findings.append(Finding(
            check_id="extract.receipt.digests",
            subject_id=artifact_id,
            state=CheckState.INVALID_INPUT,
            reason_code="MALFORMED_SHA256_DIGEST",
            evidence_refs=(ev_ref,),
            witness={"malformed_digests": malformed_digests},
            detail="one or more receipt digest entries are not valid 64-hex SHA-256 values",
        ))
    if digest_unknowns:
        findings.append(Finding(
            check_id="extract.receipt.digests",
            subject_id=artifact_id,
            state=CheckState.UNKNOWN,
            reason_code="UNVERIFIED_OR_MISSING_DIGEST_TARGET",
            evidence_refs=(ev_ref,),
            witness={"digest_unknowns": digest_unknowns},
            detail="one or more expected or on-disk digest targets could not be verified",
        ))
    if not digests and not malformed_digests:
        findings.append(Finding(
            check_id="extract.receipt.digests",
            subject_id=artifact_id,
            state=CheckState.UNKNOWN,
            reason_code="NO_SHA256_DIGESTS_IN_RECEIPT",
            evidence_refs=(ev_ref,),
            detail="receipt contains zero valid SHA-256 digests",
        ))
    if (
        digests
        and not digest_contradictions
        and not path_traversal_errors
        and not malformed_digests
        and not digest_unknowns
    ):
        findings.append(Finding(
            check_id="extract.receipt.digests",
            subject_id=artifact_id,
            state=CheckState.SATISFIED,
            reason_code="RECEIPT_DIGESTS_CONSISTENT",
            evidence_refs=(ev_ref,),
            witness={
                "digest_count": len(digests),
                "verified_on_disk_count": len(verified_on_disk),
            },
            detail="all extracted SHA-256 digests are well-formed and consistent with checked targets",
        ))

    # Coverage check: witnessed gaps -> QUE (WITNESSED_GAP); unknown fields -> WEI (UNKNOWN)
    witnessed_gaps: list[str] = []
    for gap_key in ("coverage_gaps", "withheld_files", "external_private_files", "skipped_checks"):
        gval = parsed_obj.get(gap_key)
        if isinstance(gval, list):
            for entry in gval:
                if isinstance(entry, str) and entry.strip():
                    witnessed_gaps.append(f"{gap_key}:{entry.strip()}")
                elif isinstance(entry, Mapping):
                    witnessed_gaps.append(f"{gap_key}:{canonical_sha256(entry)[:12]}")
        elif gval is not None:
            unread_items.append({
                "locator": f"$.{gap_key}",
                "kind": "malformed_coverage_gap_field",
                "reason": "MALFORMED_COVERAGE_GAP_FIELD",
            })

    if unknown_keys:
        findings.append(Finding(
            check_id="extract.receipt.coverage",
            subject_id=artifact_id,
            state=CheckState.UNKNOWN,
            reason_code="UNRECOGNIZED_RECEIPT_FIELDS",
            evidence_refs=(ev_ref,),
            witness={"unknown_fields": unknown_keys},
            detail=f"unrecognized top-level receipt field(s) left unread: {', '.join(unknown_keys)}",
        ))
    if witnessed_gaps:
        findings.append(Finding(
            check_id="extract.receipt.coverage",
            subject_id=artifact_id,
            state=CheckState.WITNESSED_GAP,
            reason_code="RECEIPT_WITNESSED_COVERAGE_GAP",
            evidence_refs=(ev_ref,),
            witness={"witnessed_gaps": witnessed_gaps},
            detail=f"receipt explicitly witnesses {len(witnessed_gaps)} coverage gap(s) / withheld artifact(s)",
        ))
        attention_channels["receipt_failures_and_gaps"].append({
            "item_id": f"receipt:gaps:{len(witnessed_gaps)}",
            "channel_id": "receipt_failures_and_gaps",
            "kind": "slow_harm",
            "salience": 110,
            "attention_cost": 1,
            "factually_true": True,
            "epoch": 0,
            "summary": f"witnessed coverage gaps: {len(witnessed_gaps)}",
        })
    if not unknown_keys and not witnessed_gaps:
        findings.append(Finding(
            check_id="extract.receipt.coverage",
            subject_id=artifact_id,
            state=CheckState.SATISFIED,
            reason_code="RECEIPT_SCHEMA_COVERAGE_COMPLETE",
            evidence_refs=(ev_ref,),
            detail="all top-level receipt fields recognized and zero coverage gaps witnessed",
        ))

    # Optional downstream records: action_request & meta_revision_proposal
    action_records: list[dict[str, Any]] = []
    if "action_request" in parsed_obj and parsed_obj["action_request"] is not None:
        raw_action = parsed_obj["action_request"]
        if not isinstance(raw_action, Mapping):
            unread_items.append({
                "locator": "$.action_request",
                "kind": "malformed_action_request",
                "reason": "MALFORMED_RECEIPT_ACTION_REQUEST",
            })
            findings.append(Finding(
                check_id="extract.receipt.required_fields",
                subject_id=artifact_id,
                state=CheckState.INVALID_INPUT,
                reason_code="MALFORMED_RECEIPT_ACTION_REQUEST",
                evidence_refs=(ev_ref,),
                detail="receipt action_request must be a JSON object",
            ))
        else:
            act_type = raw_action.get("action_type")
            act_target = raw_action.get("target")
            raw_rev = raw_action.get("reversible")
            raw_ora = raw_action.get("has_independent_oracle", False)
            raw_conf = raw_action.get("user_confirmed", False)
            bad_action = (
                not isinstance(act_type, str)
                or not act_type.strip()
                or not isinstance(act_target, str)
                or (raw_rev is not None and not isinstance(raw_rev, bool))
                or not isinstance(raw_ora, bool)
                or not isinstance(raw_conf, bool)
            )
            if bad_action:
                unread_items.append({
                    "locator": "$.action_request",
                    "kind": "malformed_action_request",
                    "reason": "MALFORMED_RECEIPT_ACTION_REQUEST",
                })
                findings.append(Finding(
                    check_id="extract.receipt.required_fields",
                    subject_id=artifact_id,
                    state=CheckState.INVALID_INPUT,
                    reason_code="MALFORMED_RECEIPT_ACTION_REQUEST",
                    evidence_refs=(ev_ref,),
                    detail="receipt action_request has missing or invalid action_type/target/bool fields",
                ))
            else:
                action_records.append({
                    "action_type": act_type.strip(),
                    "target": act_target,
                    "provenance_channel": str(raw_action.get("provenance_channel") or "MIXED_TAINTED"),
                    "reversible": raw_rev,
                    "has_independent_oracle": raw_ora,
                    "user_confirmed": raw_conf,
                })

    meta_handoff: dict[str, Any]
    raw_meta = parsed_obj.get("meta_revision_proposal")
    if isinstance(raw_meta, Mapping):
        try:
            meta_eval = evaluate_meta_revision_proposal(raw_meta)
            meta_handoff = {
                "ready_for_meta_revision_guard": True,
                "proposal": dict(raw_meta),
                "meta_revision_guard_verdict": meta_eval["decision"]["verdict"],
                "meta_revision_guard_exit_code": meta_eval["decision"]["exit_code"],
                "meta_revision_report_sha256": meta_eval["report_sha256"],
            }
        except ValueError as exc:
            meta_handoff = {
                "ready_for_meta_revision_guard": False,
                "proposal_error": str(exc),
                "missing_required_fields": ["valid_meta_revision_proposal"],
            }
            unread_items.append({
                "locator": "$.meta_revision_proposal",
                "kind": "malformed_meta_revision_proposal",
                "reason": "MALFORMED_EMBEDDED_META_PROPOSAL",
            })
            findings.append(Finding(
                check_id="extract.receipt.required_fields",
                subject_id=artifact_id,
                state=CheckState.INVALID_INPUT,
                reason_code="MALFORMED_EMBEDDED_META_PROPOSAL",
                evidence_refs=(ev_ref,),
                witness={"error": str(exc)},
                detail=f"embedded meta_revision_proposal failed strict validation: {exc}",
            ))
    else:
        meta_handoff = {
            "ready_for_meta_revision_guard": False,
            "missing_required_fields": ["meta_revision_proposal"],
            "note": "B-INPUT (未): receipt contains no structured meta_revision_proposal block.",
        }

    total_items = len(parsed_obj) + len(missing_fields)
    parsed_items = max(0, len(parsed_obj) - len(unknown_keys) - len(malformed_digests))
    counters = _build_counters(
        total_items=total_items,
        parsed_items=parsed_items,
        omitted=len(witnessed_gaps),
        unread_items=unread_items,
    )
    attention_payload = _build_attention_payload(
        channels=attention_channels,
        budget_total=attention_budget,
        small_gain_cap=attention_small_gain_cap,
    )

    return _finalize_extraction_report(
        extractor="ci_receipt",
        standing=standing,
        acquisition=acquisition,
        source_meta=source_meta,
        extracted={
            "receipt_schema": schema_val,
            "status_raw": raw_status,
            "status_normalized": status_norm,
            "quarantined": quarantined,
            "digests": digests,
            "verified_on_disk_digests": verified_on_disk,
            "missing_fields": missing_fields,
            "unknown_fields": unknown_keys,
            "opaque_prose_fields": opaque_prose_fields,
            "witnessed_gaps": witnessed_gaps,
            "asserted_digests": [
                {"path": p, "sha256": h} for p, h in sorted(file_digest_pairs.items())
            ],
        },
        counters=counters,
        findings=findings,
        required_checks=required_checks,
        downstream_records={
            "action_boundary_records": action_records,
            "attention_payload": attention_payload,
            "meta_revision_handoff": meta_handoff,
        },
        normative_alternatives=norm_alts,
        extra_labels={
            "signature_verified": False,
            "reexecuted_live": False,
            "opaque_prose_fields_unparsed": opaque_prose_fields,
        },
    )
