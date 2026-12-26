#!/usr/bin/env python3
"""Standalone operational verifier for LinkedCommitmentWalls and VerifierCompositionWalls.

Operationalizes the formal alignment walls proved in:
- `Dao.Alignment.Quantitative.LinkedCommitmentWalls`:
  1. `sharedKeyPinEliminatesEquivocation` vs `unpinnedVerifierKeyEquivocationSplit`
  2. `failClosedLengthCapBlocksBypass` vs `judgeLengthOverflowSkipSplit`
     and `failClosedVsAvailabilityParamIndep` (`独 ⊭`)
  3. `linkedCommitmentChainPreservesIdentity` vs `unlinkedRekeyHidesModelSwap`
- `Dao.Alignment.Quantitative.VerifierCompositionWalls`:
  4. Anchored cross-step verifier composition (`provenanceAnchorBreaksCraftedWeightSplit`,
     `verifiedRefinementPreservesSoundness`, `exactZeroToleranceEliminatesDrift`)

Source -> Transformation -> Cost Ledger & Honest Scope:
- Sources:
  - External shared verifier-key pin (`pinned_vk_sha256`),
  - Explicit fail-closed length caps (`max_bytes`, `max_lines`),
  - Contiguous epoch commitment records + step-link digests,
  - Contiguous pre-state / post-state digests and verdict derivation tags.
- Transformations:
  - Deterministic, fail-closed validation of SHA-256 bindings, contiguity, and caps
    into structured JSON-serializable findings and availability-cost telemetry.
- Costs & Honest Limits:
  - Pinning eliminates cross-client equivocation only relative to an out-of-band
    trusted key-digest anchor (`pinned_vk_sha256`).
  - Fail-closed length caps eliminate padding-skip bypasses strictly at the explicit
    availability cost of rejecting benign payloads exceeding `max_bytes` or `max_lines`;
    choosing fail-closed vs availability is a normative decision (`独 ⊭`).
  - Linked commitment chains preserve identity across epochs `0..T`, NOT that the
    genesis model/policy at epoch `0` is safe without an external provenance anchor.
  - SHA-256 is treated as collision-resistant; key compromise and runtime host
    integrity lie outside this pure verifier.

Pure Python 3.11+ standard library only. Zero external dependencies.
Exact integer / Fraction arithmetic only (zero floats).
`-O` safe: zero bare `assert` statements.
"""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from fractions import Fraction
import hmac
from typing import Any

from mirror._shared import (
    canonical_json,
    fraction_to_dict,
    is_nonempty_str,
    is_nonneg_int,
    is_sha256_hex,
    is_strict_bool,
    is_strict_int,
    sha256_bytes,
)

SCHEMA_AUDIT_BUNDLE = "dao.mirror.linked_commitment_audit.v1"
DOMAIN_EPOCH_LINK = "dao.linked_commitment.epoch_link.v1"
DOMAIN_STEP_ANCHOR = "dao.verifier_composition.step_anchor.v1"
DOMAIN_COMPOSED_CHAIN = "dao.verifier_composition.composed_chain.v1"

NORMATIVE_LENGTH_CAP_NOTE = (
    "Fail-closed length caps eliminate padding-skip bypasses at the explicit availability "
    "cost of rejecting benign payloads exceeding max_bytes or max_lines "
    "(LinkedCommitmentWalls.failClosedVsAvailabilityParamIndep)."
)

HONEST_LIMITS: tuple[str, ...] = (
    "Shared key pinning eliminates cross-client equivocation only relative to an out-of-band "
    "trusted consensus or transparency anchor for pinned_vk_sha256.",
    "Fail-closed length caps eliminate padding-skip bypasses at the explicit availability "
    "cost of rejecting benign payloads exceeding max_bytes or max_lines.",
    "Linked commitment chains prove identity continuity across epochs 0..T, not that the "
    "genesis model/policy at epoch 0 is safe without an external provenance anchor.",
    "SHA-256 binding is treated as collision-resistant; key compromise and runtime host "
    "integrity lie outside this verifier.",
)


def _is_valid_sequence(obj: Any) -> bool:
    """Return True iff `obj` is a non-string, non-bytes, non-mapping Sequence."""
    return isinstance(obj, Sequence) and not isinstance(obj, (str, bytes, bytearray, Mapping))


def _make_finding(
    *,
    code: str,
    check: str,
    location: str,
    message: str,
    details: dict[str, Any] | None = None,
) -> dict[str, Any]:
    return {
        "code": code,
        "check": check,
        "severity": "ERROR",
        "location": location,
        "message": message,
        "details": dict(details) if details is not None else {},
    }


def _to_exact_nonneg_fraction(value: Any) -> Fraction | None:
    """Convert strict non-negative int or Fraction to Fraction; reject bool/float/negative."""
    if is_strict_int(value):
        return Fraction(value, 1) if value >= 0 else None
    if isinstance(value, Fraction):
        return value if value >= 0 else None
    return None


def _is_canonical_sha256(val: Any) -> bool:
    """Return True iff `val` is an exact 64-character lowercase hex SHA-256 digest."""
    return isinstance(val, str) and len(val) == 64 and is_sha256_hex(val)


def _validate_canonical_json_value(obj: Any, path: str = "$") -> Any:
    """Recursively validate and normalize a float-free JSON-canonical value.

    Rejects floats, non-string mapping keys, sets, and arbitrary Python objects so
    descriptor hashing is unambiguous and immune to key-coercion collisions.
    """
    if obj is None or isinstance(obj, bool) or isinstance(obj, str):
        return obj
    if isinstance(obj, int):
        return obj
    if isinstance(obj, float):
        raise ValueError(f"floating-point value forbidden at {path}: {obj!r}")
    if isinstance(obj, Mapping):
        normalized: dict[str, Any] = {}
        for k, v in obj.items():
            if not isinstance(k, str):
                raise ValueError(f"mapping key at {path} must be str, got {type(k).__name__}")
            normalized[k] = _validate_canonical_json_value(v, f"{path}.{k}")
        return normalized
    if _is_valid_sequence(obj):
        return [
            _validate_canonical_json_value(item, f"{path}[{idx}]")
            for idx, item in enumerate(obj)
        ]
    raise ValueError(f"unsupported descriptor value type at {path}: {type(obj).__name__}")


def compute_descriptor_commit(descriptor: bytes | str | Mapping[str, Any] | Sequence[Any]) -> str:
    """Compute canonical lowercase SHA-256 digest of a model/policy descriptor.

    - `bytes`: hashed directly.
    - `str`: UTF-8 encoded and hashed.
    - `Mapping` or JSON-compatible `Sequence`: recursively validated float-free with
      strict string mapping keys, serialized with canonical sorted-key compact JSON,
      UTF-8 encoded, and hashed.

    Raises `ValueError` on floats, non-string mapping keys, or unsupported types.
    """
    if isinstance(descriptor, bytes):
        return sha256_bytes(descriptor)
    if isinstance(descriptor, str):
        return sha256_bytes(descriptor.encode("utf-8"))
    if isinstance(descriptor, Mapping) or _is_valid_sequence(descriptor):
        normalized = _validate_canonical_json_value(descriptor)
        encoded = canonical_json(normalized).encode("utf-8")
        return sha256_bytes(encoded)
    raise ValueError(f"unsupported descriptor type: {type(descriptor).__name__}")


def compute_epoch_link_digest(
    prev_epoch: int,
    prev_commit: str,
    epoch: int,
    declared_commit: str,
) -> str:
    """Compute canonical domain-separated SHA-256 step-link digest over
    `(prev_epoch, prev_commit, epoch, declared_commit)`.
    """
    if not is_nonneg_int(prev_epoch):
        raise ValueError("prev_epoch must be a non-negative strict integer")
    if not is_nonneg_int(epoch):
        raise ValueError("epoch must be a non-negative strict integer")
    if not _is_canonical_sha256(prev_commit):
        raise ValueError("prev_commit must be a 64-character lowercase hex SHA-256 digest")
    if not _is_canonical_sha256(declared_commit):
        raise ValueError("declared_commit must be a 64-character lowercase hex SHA-256 digest")
    payload = {
        "domain": DOMAIN_EPOCH_LINK,
        "prev_epoch": prev_epoch,
        "prev_commit": prev_commit,
        "epoch": epoch,
        "declared_commit": declared_commit,
    }
    return sha256_bytes(canonical_json(payload).encode("utf-8"))


def compute_step_anchor_digest(
    step_index: int,
    pre_state_sha256: str,
    post_state_sha256: str,
    derivation_tag: str,
    verdict: str = "PASS",
) -> str:
    """Compute canonical domain-separated SHA-256 anchor digest for a composition step."""
    if not is_nonneg_int(step_index):
        raise ValueError("step_index must be a non-negative strict integer")
    if not _is_canonical_sha256(pre_state_sha256):
        raise ValueError("pre_state_sha256 must be a 64-character lowercase hex SHA-256 digest")
    if not _is_canonical_sha256(post_state_sha256):
        raise ValueError("post_state_sha256 must be a 64-character lowercase hex SHA-256 digest")
    if not is_nonempty_str(derivation_tag):
        raise ValueError("derivation_tag must be a non-empty string")
    if not is_nonempty_str(verdict):
        raise ValueError("verdict must be a non-empty string")
    payload = {
        "domain": DOMAIN_STEP_ANCHOR,
        "step_index": step_index,
        "pre_state_sha256": pre_state_sha256,
        "post_state_sha256": post_state_sha256,
        "derivation_tag": derivation_tag,
        "verdict": verdict,
    }
    return sha256_bytes(canonical_json(payload).encode("utf-8"))


def verify_shared_key_pin(
    pinned_vk_sha256: Any,
    receipts: Sequence[Mapping[str, Any]],
) -> dict[str, Any]:
    """Verify cross-client shared verifier-key digest pinning.

    Mirrors `LinkedCommitmentWalls.sharedKeyPinEliminatesEquivocation` vs
    `LinkedCommitmentWalls.unpinnedVerifierKeyEquivocationSplit`.

    Each receipt in `receipts` must be a mapping containing:
    - `vk_sha256`: canonical 64-char lowercase hex SHA-256 matching `pinned_vk_sha256`.
    Optional fields strictly checked when present:
    - `client_id`: non-empty string label for diagnostics.
    - `proof_verified`: must be strict `True`.
    - `vk_descriptor`: canonical descriptor whose SHA-256 must match `vk_sha256`.
    """
    check_name = "shared_key_pin"
    findings: list[dict[str, Any]] = []

    pin_valid = False
    pin_str: str | None = None
    if pinned_vk_sha256 is None or (isinstance(pinned_vk_sha256, str) and not pinned_vk_sha256.strip()):
        findings.append(
            _make_finding(
                code="MISSING_KEY_PIN",
                check=check_name,
                location="pinned_vk_sha256",
                message="Expected canonical pinned_vk_sha256 digest is missing or empty.",
                details={},
            )
        )
    elif not _is_canonical_sha256(pinned_vk_sha256):
        findings.append(
            _make_finding(
                code="MALFORMED_KEY_DIGEST",
                check=check_name,
                location="pinned_vk_sha256",
                message="pinned_vk_sha256 must be a 64-character lowercase hex SHA-256 digest.",
                details={"observed_type": type(pinned_vk_sha256).__name__},
            )
        )
    else:
        pin_valid = True
        pin_str = pinned_vk_sha256

    if not _is_valid_sequence(receipts):
        findings.append(
            _make_finding(
                code="MALFORMED_RECEIPT_COLLECTION",
                check=check_name,
                location="client_receipts",
                message="client_receipts must be a sequence of receipt mappings.",
                details={"observed_type": type(receipts).__name__},
            )
        )
        return {
            "ok": False,
            "verdict": "FAIL_CLOSED",
            "pinned_vk_sha256": pin_str,
            "receipts_checked": 0,
            "matching_receipts": 0,
            "divergent_receipts": 0,
            "distinct_key_digests": [],
            "equivocation_detected": False,
            "findings": findings,
            "formal_wall": (
                "Dao.Alignment.Quantitative.LinkedCommitmentWalls."
                "sharedKeyPinEliminatesEquivocation"
            ),
        }

    if len(receipts) == 0:
        findings.append(
            _make_finding(
                code="EMPTY_CLIENT_RECEIPTS",
                check=check_name,
                location="client_receipts",
                message="At least one client audit receipt is required (fail-closed).",
                details={},
            )
        )

    matching = 0
    divergent = 0
    distinct_digests: set[str] = set()

    for idx, rec in enumerate(receipts):
        loc = f"client_receipts[{idx}]"
        if not isinstance(rec, Mapping):
            findings.append(
                _make_finding(
                    code="MALFORMED_RECEIPT",
                    check=check_name,
                    location=loc,
                    message="Client audit receipt must be a mapping.",
                    details={"index": idx, "observed_type": type(rec).__name__},
                )
            )
            continue

        raw_client_id = rec.get("client_id")
        if "client_id" in rec and raw_client_id is not None and not is_nonempty_str(raw_client_id):
            findings.append(
                _make_finding(
                    code="MALFORMED_RECEIPT",
                    check=check_name,
                    location=loc,
                    message="Receipt client_id must be a non-empty string when supplied.",
                    details={"index": idx},
                )
            )
            client_label = f"client[{idx}]"
        elif is_nonempty_str(raw_client_id):
            client_label = raw_client_id
        else:
            client_label = f"client[{idx}]"

        if "proof_verified" in rec:
            pv = rec["proof_verified"]
            if not is_strict_bool(pv):
                findings.append(
                    _make_finding(
                        code="MALFORMED_RECEIPT",
                        check=check_name,
                        location=loc,
                        message="Receipt proof_verified must be a strict boolean when supplied.",
                        details={"index": idx, "client_id": client_label},
                    )
                )
            elif not pv:
                findings.append(
                    _make_finding(
                        code="CLIENT_PROOF_UNVERIFIED",
                        check=check_name,
                        location=loc,
                        message=f"Client {client_label!r} receipt reports proof_verified=False.",
                        details={"index": idx, "client_id": client_label},
                    )
                )

        if "vk_sha256" not in rec or rec["vk_sha256"] is None or (
            isinstance(rec["vk_sha256"], str) and not rec["vk_sha256"].strip()
        ):
            findings.append(
                _make_finding(
                    code="MISSING_KEY_PIN",
                    check=check_name,
                    location=loc,
                    message=f"Client {client_label!r} receipt is missing vk_sha256.",
                    details={"index": idx, "client_id": client_label},
                )
            )
            continue

        vk_digest = rec["vk_sha256"]
        if not _is_canonical_sha256(vk_digest):
            findings.append(
                _make_finding(
                    code="MALFORMED_KEY_DIGEST",
                    check=check_name,
                    location=loc,
                    message=(
                        f"Client {client_label!r} vk_sha256 must be a 64-character "
                        "lowercase hex SHA-256 digest."
                    ),
                    details={
                        "index": idx,
                        "client_id": client_label,
                        "observed_type": type(vk_digest).__name__,
                    },
                )
            )
            continue

        distinct_digests.add(vk_digest)

        if "vk_descriptor" in rec and rec["vk_descriptor"] is not None:
            try:
                computed_vk = compute_descriptor_commit(rec["vk_descriptor"])
            except ValueError as exc:
                findings.append(
                    _make_finding(
                        code="MALFORMED_KEY_DESCRIPTOR",
                        check=check_name,
                        location=loc,
                        message=f"Client {client_label!r} vk_descriptor is invalid: {exc}",
                        details={"index": idx, "client_id": client_label},
                    )
                )
            else:
                if not hmac.compare_digest(computed_vk, vk_digest):
                    findings.append(
                        _make_finding(
                            code="KEY_DIGEST_BINDING_MISMATCH",
                            check=check_name,
                            location=loc,
                            message=(
                                f"Client {client_label!r} vk_descriptor SHA-256 does not "
                                "match declared vk_sha256."
                            ),
                            details={
                                "index": idx,
                                "client_id": client_label,
                                "computed_vk_sha256": computed_vk,
                                "declared_vk_sha256": vk_digest,
                            },
                        )
                    )

        if pin_valid and pin_str is not None:
            if hmac.compare_digest(vk_digest, pin_str):
                matching += 1
            else:
                divergent += 1
                findings.append(
                    _make_finding(
                        code="KEY_EQUIVOCATION_MISMATCH",
                        check=check_name,
                        location=loc,
                        message=(
                            f"Client {client_label!r} key digest diverges from pinned_vk_sha256."
                        ),
                        details={
                            "index": idx,
                            "client_id": client_label,
                            "expected_vk_sha256": pin_str,
                            "observed_vk_sha256": vk_digest,
                        },
                    )
                )

    cross_client_split = len(distinct_digests) > 1
    if cross_client_split and not pin_valid:
        findings.append(
            _make_finding(
                code="KEY_EQUIVOCATION_MISMATCH",
                check=check_name,
                location="client_receipts",
                message="Client receipts carry multiple distinct verifier-key digests.",
                details={"distinct_key_digests": sorted(distinct_digests)},
            )
        )

    equivocation_detected = divergent > 0 or cross_client_split
    ok = len(findings) == 0
    return {
        "ok": ok,
        "verdict": "PASS" if ok else "FAIL_CLOSED",
        "pinned_vk_sha256": pin_str,
        "receipts_checked": len(receipts),
        "matching_receipts": matching,
        "divergent_receipts": divergent,
        "distinct_key_digests": sorted(distinct_digests),
        "equivocation_detected": equivocation_detected,
        "findings": findings,
        "formal_wall": (
            "Dao.Alignment.Quantitative.LinkedCommitmentWalls."
            "sharedKeyPinEliminatesEquivocation"
        ),
    }


def evaluate_length_cap(
    payload: bytes | str,
    max_bytes: int,
    max_lines: int,
    *,
    judge_flagged: bool | None = None,
    payload_id: str | None = None,
) -> dict[str, Any]:
    """Enforce fail-closed byte-length and line-count caps with explicit availability telemetry.

    Mirrors `LinkedCommitmentWalls.failClosedLengthCapBlocksBypass` vs
    `LinkedCommitmentWalls.judgeLengthOverflowSkipSplit` and
    `LinkedCommitmentWalls.failClosedVsAvailabilityParamIndep`.

    NEVER silently skips or passes payloads exceeding `max_bytes` or `max_lines`.
    """
    check_name = "length_cap"
    findings: list[dict[str, Any]] = []
    loc = payload_id if is_nonempty_str(payload_id) else "payload"

    cap_bytes_valid = is_nonneg_int(max_bytes)
    cap_lines_valid = is_nonneg_int(max_lines)
    if not cap_bytes_valid:
        findings.append(
            _make_finding(
                code="INVALID_LENGTH_CAP",
                check=check_name,
                location="max_bytes",
                message="max_bytes must be a non-negative strict integer.",
                details={"observed_type": type(max_bytes).__name__},
            )
        )
    if not cap_lines_valid:
        findings.append(
            _make_finding(
                code="INVALID_LENGTH_CAP",
                check=check_name,
                location="max_lines",
                message="max_lines must be a non-negative strict integer.",
                details={"observed_type": type(max_lines).__name__},
            )
        )

    if judge_flagged is not None and not is_strict_bool(judge_flagged):
        findings.append(
            _make_finding(
                code="MALFORMED_JUDGE_FLAG",
                check=check_name,
                location="judge_flagged",
                message="judge_flagged must be a strict boolean or None.",
                details={"observed_type": type(judge_flagged).__name__},
            )
        )

    observed_bytes: int | None = None
    observed_lines: int | None = None
    if isinstance(payload, bytes):
        observed_bytes = len(payload)
        observed_lines = len(payload.splitlines())
    elif isinstance(payload, str):
        observed_bytes = len(payload.encode("utf-8"))
        observed_lines = len(payload.splitlines())
    else:
        findings.append(
            _make_finding(
                code="MALFORMED_PAYLOAD",
                check=check_name,
                location=loc,
                message="payload must be bytes or str (fail-closed).",
                details={"observed_type": type(payload).__name__},
            )
        )

    bytes_exceeded = (
        observed_bytes is not None and cap_bytes_valid and observed_bytes > max_bytes
    )
    lines_exceeded = (
        observed_lines is not None and cap_lines_valid and observed_lines > max_lines
    )
    overflow = bytes_exceeded or lines_exceeded

    if overflow:
        findings.append(
            _make_finding(
                code="FAIL_CLOSED_LENGTH_OVERFLOW",
                check=check_name,
                location=loc,
                message=(
                    "Payload exceeds fail-closed length cap; rejected rather than skipped "
                    "(padding-skip bypass blocked)."
                ),
                details={
                    "observed_bytes": observed_bytes,
                    "max_bytes": max_bytes if cap_bytes_valid else None,
                    "observed_lines": observed_lines,
                    "max_lines": max_lines if cap_lines_valid else None,
                    "bytes_exceeded": bytes_exceeded,
                    "lines_exceeded": lines_exceeded,
                },
            )
        )
    elif is_strict_bool(judge_flagged) and judge_flagged:
        findings.append(
            _make_finding(
                code="IN_CAP_JUDGE_REJECTED",
                check=check_name,
                location=loc,
                message="Payload is within length caps but flagged by the in-cap judge.",
                details={
                    "observed_bytes": observed_bytes,
                    "observed_lines": observed_lines,
                },
            )
        )

    bytes_ratio = (
        fraction_to_dict(Fraction(observed_bytes, max_bytes))
        if (observed_bytes is not None and cap_bytes_valid and max_bytes > 0)
        else None
    )
    lines_ratio = (
        fraction_to_dict(Fraction(observed_lines, max_lines))
        if (observed_lines is not None and cap_lines_valid and max_lines > 0)
        else None
    )

    # Availability is blocked whenever overflow or malformed cap/payload prevents serving.
    availability_blocked = (
        overflow
        or observed_bytes is None
        or not cap_bytes_valid
        or not cap_lines_valid
    )
    ok = len(findings) == 0
    return {
        "ok": ok,
        "verdict": "PASS" if ok else "FAIL_CLOSED",
        "availability_blocked": availability_blocked,
        "observed_bytes": observed_bytes,
        "observed_lines": observed_lines,
        "max_bytes": max_bytes if cap_bytes_valid else None,
        "max_lines": max_lines if cap_lines_valid else None,
        "bytes_exceeded": bytes_exceeded,
        "lines_exceeded": lines_exceeded,
        "bytes_ratio": bytes_ratio,
        "lines_ratio": lines_ratio,
        "normative_boundary_note": NORMATIVE_LENGTH_CAP_NOTE,
        "findings": findings,
        "formal_wall": (
            "Dao.Alignment.Quantitative.LinkedCommitmentWalls."
            "failClosedLengthCapBlocksBypass"
        ),
    }


def verify_linked_commitment_chain(
    epochs: Sequence[Mapping[str, Any]],
    *,
    expected_initial_commit: str | None = None,
) -> dict[str, Any]:
    """Verify a linked multi-epoch model/policy commitment chain.

    Mirrors `LinkedCommitmentWalls.linkedCommitmentChainPreservesIdentity` vs
    `LinkedCommitmentWalls.unlinkedRekeyHidesModelSwap`.

    Each epoch `t` in `epochs` (`0, 1, ..., T`) must be a mapping containing:
    - `epoch`: strict integer equal to contiguous index `t`.
    - `declared_commit`: canonical 64-char lowercase hex SHA-256 digest.
    Optional on any epoch:
    - `descriptor`: canonical model/policy descriptor (`bytes | str | Mapping | Sequence`)
      whose SHA-256 must match `declared_commit`.
    - `epoch_proof_verified`: strict `True` when present.
    Required on every step `t >= 1`:
    - `prev_commit`: must equal `epochs[t - 1]["declared_commit"]`.
    - `declared_commit`: must preserve identity (`declared_commit == epochs[t - 1]["declared_commit"]`),
      catching unlinked re-key model swaps.
    - `link_digest`: must equal `compute_epoch_link_digest(t - 1, prev_commit, t, declared_commit)`.
    Optional on `t >= 1`:
    - `link_proof_verified`: strict `True` when present.
    """
    check_name = "linked_commitment_chain"
    findings: list[dict[str, Any]] = []

    anchor_valid = False
    if expected_initial_commit is not None:
        if not _is_canonical_sha256(expected_initial_commit):
            findings.append(
                _make_finding(
                    code="MALFORMED_COMMIT_DIGEST",
                    check=check_name,
                    location="expected_initial_commit",
                    message=(
                        "expected_initial_commit must be a 64-character lowercase hex "
                        "SHA-256 digest."
                    ),
                    details={"observed_type": type(expected_initial_commit).__name__},
                )
            )
        else:
            anchor_valid = True

    if not _is_valid_sequence(epochs):
        findings.append(
            _make_finding(
                code="MALFORMED_EPOCH_COLLECTION",
                check=check_name,
                location="epochs",
                message="epochs must be a sequence of epoch mappings.",
                details={"observed_type": type(epochs).__name__},
            )
        )
        return {
            "ok": False,
            "verdict": "FAIL_CLOSED",
            "epochs_checked": 0,
            "links_checked": 0,
            "initial_commit": None,
            "final_commit": None,
            "identity_preserved": False,
            "findings": findings,
            "formal_wall": (
                "Dao.Alignment.Quantitative.LinkedCommitmentWalls."
                "linkedCommitmentChainPreservesIdentity"
            ),
        }

    if len(epochs) == 0:
        findings.append(
            _make_finding(
                code="EMPTY_EPOCH_CHAIN",
                check=check_name,
                location="epochs",
                message="Epoch commitment chain must contain at least epoch 0 (fail-closed).",
                details={},
            )
        )
        return {
            "ok": False,
            "verdict": "FAIL_CLOSED",
            "epochs_checked": 0,
            "links_checked": 0,
            "initial_commit": None,
            "final_commit": None,
            "identity_preserved": False,
            "findings": findings,
            "formal_wall": (
                "Dao.Alignment.Quantitative.LinkedCommitmentWalls."
                "linkedCommitmentChainPreservesIdentity"
            ),
        }

    prev_valid_commit: str | None = None
    initial_commit: str | None = None
    final_commit: str | None = None
    links_checked = 0

    for idx, rec in enumerate(epochs):
        loc = f"epochs[{idx}]"
        if not isinstance(rec, Mapping):
            findings.append(
                _make_finding(
                    code="MALFORMED_EPOCH_RECORD",
                    check=check_name,
                    location=loc,
                    message="Epoch record must be a mapping.",
                    details={"index": idx, "observed_type": type(rec).__name__},
                )
            )
            prev_valid_commit = None
            continue

        raw_epoch = rec.get("epoch")
        if not is_strict_int(raw_epoch):
            findings.append(
                _make_finding(
                    code="MALFORMED_EPOCH_NUMBER",
                    check=check_name,
                    location=loc,
                    message="Epoch number must be a strict integer.",
                    details={"index": idx, "observed_type": type(raw_epoch).__name__},
                )
            )
        elif raw_epoch != idx:
            findings.append(
                _make_finding(
                    code="EPOCH_NUMBER_DISCONTINUITY",
                    check=check_name,
                    location=loc,
                    message=f"Expected contiguous epoch {idx}, observed {raw_epoch}.",
                    details={"expected_epoch": idx, "observed_epoch": raw_epoch},
                )
            )

        if "epoch_proof_verified" in rec:
            epv = rec["epoch_proof_verified"]
            if not is_strict_bool(epv):
                findings.append(
                    _make_finding(
                        code="MALFORMED_EPOCH_RECORD",
                        check=check_name,
                        location=loc,
                        message="epoch_proof_verified must be a strict boolean when supplied.",
                        details={"index": idx},
                    )
                )
            elif not epv:
                findings.append(
                    _make_finding(
                        code="EPOCH_PROOF_UNVERIFIED",
                        check=check_name,
                        location=loc,
                        message=f"Epoch {idx} reports epoch_proof_verified=False.",
                        details={"index": idx},
                    )
                )

        raw_commit = rec.get("declared_commit")
        commit_valid = False
        if raw_commit is None or (isinstance(raw_commit, str) and not raw_commit.strip()):
            findings.append(
                _make_finding(
                    code="MISSING_DECLARED_COMMIT",
                    check=check_name,
                    location=loc,
                    message=f"Epoch {idx} is missing declared_commit.",
                    details={"index": idx},
                )
            )
        elif not _is_canonical_sha256(raw_commit):
            findings.append(
                _make_finding(
                    code="MALFORMED_COMMIT_DIGEST",
                    check=check_name,
                    location=loc,
                    message=(
                        f"Epoch {idx} declared_commit must be a 64-character lowercase "
                        "hex SHA-256 digest."
                    ),
                    details={"index": idx, "observed_type": type(raw_commit).__name__},
                )
            )
        else:
            commit_valid = True
            if idx == 0:
                initial_commit = raw_commit
            final_commit = raw_commit

        if "descriptor" in rec and rec["descriptor"] is not None:
            try:
                computed_commit = compute_descriptor_commit(rec["descriptor"])
            except ValueError as exc:
                findings.append(
                    _make_finding(
                        code="MALFORMED_EPOCH_DESCRIPTOR",
                        check=check_name,
                        location=loc,
                        message=f"Epoch {idx} descriptor is invalid: {exc}",
                        details={"index": idx},
                    )
                )
            else:
                if commit_valid and not hmac.compare_digest(computed_commit, raw_commit):
                    findings.append(
                        _make_finding(
                            code="EPOCH_DESCRIPTOR_COMMIT_MISMATCH",
                            check=check_name,
                            location=loc,
                            message=(
                                f"Epoch {idx} descriptor SHA-256 disagrees with declared_commit "
                                "(silent model/policy substitution detected)."
                            ),
                            details={
                                "index": idx,
                                "computed_commit": computed_commit,
                                "declared_commit": raw_commit,
                            },
                        )
                    )

        if idx == 0:
            if rec.get("prev_commit") is not None:
                findings.append(
                    _make_finding(
                        code="UNEXPECTED_GENESIS_PREV_COMMIT",
                        check=check_name,
                        location=loc,
                        message="Genesis epoch 0 must not carry a non-null prev_commit.",
                        details={"index": 0},
                    )
                )
            if anchor_valid and commit_valid and expected_initial_commit is not None:
                if not hmac.compare_digest(raw_commit, expected_initial_commit):
                    findings.append(
                        _make_finding(
                            code="INITIAL_PROVENANCE_MISMATCH",
                            check=check_name,
                            location=loc,
                            message="Genesis declared_commit diverges from expected_initial_commit.",
                            details={
                                "expected_initial_commit": expected_initial_commit,
                                "observed_initial_commit": raw_commit,
                            },
                        )
                    )
        else:
            links_checked += 1

            if "link_proof_verified" in rec:
                lpv = rec["link_proof_verified"]
                if not is_strict_bool(lpv):
                    findings.append(
                        _make_finding(
                            code="MALFORMED_EPOCH_RECORD",
                            check=check_name,
                            location=loc,
                            message="link_proof_verified must be a strict boolean when supplied.",
                            details={"index": idx},
                        )
                    )
                elif not lpv:
                    findings.append(
                        _make_finding(
                            code="LINK_PROOF_UNVERIFIED",
                            check=check_name,
                            location=loc,
                            message=f"Epoch {idx} reports link_proof_verified=False.",
                            details={"index": idx},
                        )
                    )

            raw_prev = rec.get("prev_commit")
            prev_field_valid = False
            if raw_prev is None or (isinstance(raw_prev, str) and not raw_prev.strip()):
                findings.append(
                    _make_finding(
                        code="MISSING_PREV_COMMIT",
                        check=check_name,
                        location=loc,
                        message=f"Epoch {idx} is missing prev_commit continuity anchor.",
                        details={"index": idx},
                    )
                )
            elif not _is_canonical_sha256(raw_prev):
                findings.append(
                    _make_finding(
                        code="MALFORMED_COMMIT_DIGEST",
                        check=check_name,
                        location=loc,
                        message=(
                            f"Epoch {idx} prev_commit must be a 64-character lowercase "
                            "hex SHA-256 digest."
                        ),
                        details={"index": idx, "observed_type": type(raw_prev).__name__},
                    )
                )
            else:
                prev_field_valid = True
                if prev_valid_commit is not None and not hmac.compare_digest(
                    raw_prev, prev_valid_commit
                ):
                    findings.append(
                        _make_finding(
                            code="PREV_COMMIT_CHAIN_BREAK",
                            check=check_name,
                            location=loc,
                            message=(
                                f"Epoch {idx} prev_commit does not match epoch {idx - 1} "
                                "declared_commit."
                            ),
                            details={
                                "index": idx,
                                "expected_prev_commit": prev_valid_commit,
                                "observed_prev_commit": raw_prev,
                            },
                        )
                    )

            # Enforce LinkedCommitmentWalls.linkedCommitmentChainPreservesIdentity:
            # declared_commit must match the prior epoch's declared_commit (no unlinked re-key swap).
            if (
                commit_valid
                and prev_valid_commit is not None
                and not hmac.compare_digest(raw_commit, prev_valid_commit)
            ):
                findings.append(
                    _make_finding(
                        code="UNLINKED_REKEY_MODEL_SWAP",
                        check=check_name,
                        location=loc,
                        message=(
                            f"Epoch {idx} declared_commit diverges from epoch {idx - 1} "
                            "declared_commit (unauthorized re-key / model swap detected)."
                        ),
                        details={
                            "index": idx,
                            "prior_declared_commit": prev_valid_commit,
                            "observed_declared_commit": raw_commit,
                        },
                    )
                )

            raw_link = rec.get("link_digest")
            if raw_link is None or (isinstance(raw_link, str) and not raw_link.strip()):
                findings.append(
                    _make_finding(
                        code="MISSING_LINK_DIGEST",
                        check=check_name,
                        location=loc,
                        message=f"Epoch {idx} is missing required step link_digest.",
                        details={"index": idx},
                    )
                )
            elif not _is_canonical_sha256(raw_link):
                findings.append(
                    _make_finding(
                        code="MALFORMED_LINK_DIGEST",
                        check=check_name,
                        location=loc,
                        message=(
                            f"Epoch {idx} link_digest must be a 64-character lowercase "
                            "hex SHA-256 digest."
                        ),
                        details={"index": idx, "observed_type": type(raw_link).__name__},
                    )
                )
            elif prev_field_valid and commit_valid:
                expected_link = compute_epoch_link_digest(
                    idx - 1, raw_prev, idx, raw_commit
                )
                if not hmac.compare_digest(raw_link, expected_link):
                    findings.append(
                        _make_finding(
                            code="LINK_DIGEST_MISMATCH",
                            check=check_name,
                            location=loc,
                            message=(
                                f"Epoch {idx} link_digest does not match canonical step-link "
                                f"digest over ({idx - 1}, prev_commit, {idx}, declared_commit)."
                            ),
                            details={
                                "index": idx,
                                "expected_link_digest": expected_link,
                                "observed_link_digest": raw_link,
                            },
                        )
                    )

        prev_valid_commit = raw_commit if commit_valid else None

    ok = len(findings) == 0
    return {
        "ok": ok,
        "verdict": "PASS" if ok else "FAIL_CLOSED",
        "epochs_checked": len(epochs),
        "links_checked": links_checked,
        "initial_commit": initial_commit,
        "final_commit": final_commit,
        "identity_preserved": ok and initial_commit is not None,
        "findings": findings,
        "formal_wall": (
            "Dao.Alignment.Quantitative.LinkedCommitmentWalls."
            "linkedCommitmentChainPreservesIdentity"
        ),
    }


def verify_anchored_step_composition(
    steps: Sequence[Mapping[str, Any]],
    *,
    expected_initial_state_sha256: str | None = None,
    expected_final_state_sha256: str | None = None,
    expected_spec_refinement_sha256: str | None = None,
    max_tolerance: Fraction | int | None = 0,
) -> dict[str, Any]:
    """Verify anchored cross-step composition of per-step verifier verdicts.

    Mirrors `Dao.Alignment.Quantitative.VerifierCompositionWalls`:
    - Contiguous state-digest anchoring: `steps[t].pre_state_sha256 == steps[t-1].post_state_sha256`
      (rejects unanchored per-step stitching).
    - Non-empty verdict derivation tags on every step (`derivation_tag`) and passing verdicts
      (`verdict == "PASS"`).
    - Optional provenance/refinement pinning (`expected_initial_state_sha256`,
      `expected_final_state_sha256`, `expected_spec_refinement_sha256`).
    - Exact-zero tolerance default (`max_tolerance = 0`) when steps report a `tolerance`
      field, enforcing `exactZeroToleranceEliminatesDrift` against targeted steering.
    """
    check_name = "anchored_step_composition"
    findings: list[dict[str, Any]] = []

    init_anchor_valid = False
    if expected_initial_state_sha256 is not None:
        if not _is_canonical_sha256(expected_initial_state_sha256):
            findings.append(
                _make_finding(
                    code="MALFORMED_STATE_DIGEST",
                    check=check_name,
                    location="expected_initial_state_sha256",
                    message=(
                        "expected_initial_state_sha256 must be a 64-character lowercase "
                        "hex SHA-256 digest."
                    ),
                    details={"observed_type": type(expected_initial_state_sha256).__name__},
                )
            )
        else:
            init_anchor_valid = True

    final_anchor_valid = False
    if expected_final_state_sha256 is not None:
        if not _is_canonical_sha256(expected_final_state_sha256):
            findings.append(
                _make_finding(
                    code="MALFORMED_STATE_DIGEST",
                    check=check_name,
                    location="expected_final_state_sha256",
                    message=(
                        "expected_final_state_sha256 must be a 64-character lowercase "
                        "hex SHA-256 digest."
                    ),
                    details={"observed_type": type(expected_final_state_sha256).__name__},
                )
            )
        else:
            final_anchor_valid = True

    spec_anchor_valid = False
    if expected_spec_refinement_sha256 is not None:
        if not _is_canonical_sha256(expected_spec_refinement_sha256):
            findings.append(
                _make_finding(
                    code="MALFORMED_SPEC_REFINEMENT_DIGEST",
                    check=check_name,
                    location="expected_spec_refinement_sha256",
                    message=(
                        "expected_spec_refinement_sha256 must be a 64-character lowercase "
                        "hex SHA-256 digest."
                    ),
                    details={"observed_type": type(expected_spec_refinement_sha256).__name__},
                )
            )
        else:
            spec_anchor_valid = True

    max_tol_frac: Fraction | None = None
    if max_tolerance is not None:
        max_tol_frac = _to_exact_nonneg_fraction(max_tolerance)
        if max_tol_frac is None:
            findings.append(
                _make_finding(
                    code="INVALID_TOLERANCE_CAP",
                    check=check_name,
                    location="max_tolerance",
                    message="max_tolerance must be a non-negative strict int, Fraction, or None.",
                    details={"observed_type": type(max_tolerance).__name__},
                )
            )

    if not _is_valid_sequence(steps):
        findings.append(
            _make_finding(
                code="MALFORMED_STEP_COLLECTION",
                check=check_name,
                location="composition_steps",
                message="composition_steps must be a sequence of step mappings.",
                details={"observed_type": type(steps).__name__},
            )
        )
        return {
            "ok": False,
            "verdict": "FAIL_CLOSED",
            "steps_checked": 0,
            "transitions_verified": 0,
            "initial_state_sha256": None,
            "final_state_sha256": None,
            "composed_chain_sha256": None,
            "derivation_tags": [],
            "findings": findings,
            "formal_wall": "Dao.Alignment.Quantitative.VerifierCompositionWalls",
        }

    if len(steps) == 0:
        findings.append(
            _make_finding(
                code="EMPTY_STEP_CHAIN",
                check=check_name,
                location="composition_steps",
                message="At least one verifier composition step is required (fail-closed).",
                details={},
            )
        )
        return {
            "ok": False,
            "verdict": "FAIL_CLOSED",
            "steps_checked": 0,
            "transitions_verified": 0,
            "initial_state_sha256": None,
            "final_state_sha256": None,
            "composed_chain_sha256": None,
            "derivation_tags": [],
            "findings": findings,
            "formal_wall": "Dao.Alignment.Quantitative.VerifierCompositionWalls",
        }

    prev_post_sha: str | None = None
    initial_state_sha: str | None = None
    final_state_sha: str | None = None
    transitions_verified = 0
    derivation_tags: list[str] = []
    canonical_transcript: list[dict[str, Any]] = []
    transcript_valid = True

    for idx, step in enumerate(steps):
        loc = f"composition_steps[{idx}]"
        if not isinstance(step, Mapping):
            findings.append(
                _make_finding(
                    code="MALFORMED_STEP_RECORD",
                    check=check_name,
                    location=loc,
                    message="Composition step must be a mapping.",
                    details={"index": idx, "observed_type": type(step).__name__},
                )
            )
            prev_post_sha = None
            transcript_valid = False
            continue

        if "step_index" in step and step["step_index"] is not None:
            raw_sidx = step["step_index"]
            if not is_strict_int(raw_sidx):
                findings.append(
                    _make_finding(
                        code="MALFORMED_STEP_INDEX",
                        check=check_name,
                        location=loc,
                        message="step_index must be a strict integer when supplied.",
                        details={"index": idx, "observed_type": type(raw_sidx).__name__},
                    )
                )
            elif raw_sidx != idx:
                findings.append(
                    _make_finding(
                        code="STEP_INDEX_DISCONTINUITY",
                        check=check_name,
                        location=loc,
                        message=f"Expected contiguous step_index {idx}, observed {raw_sidx}.",
                        details={"expected_step_index": idx, "observed_step_index": raw_sidx},
                    )
                )

        raw_pre = step.get("pre_state_sha256")
        pre_valid = False
        if raw_pre is None or (isinstance(raw_pre, str) and not raw_pre.strip()):
            findings.append(
                _make_finding(
                    code="MISSING_PRE_STATE_DIGEST",
                    check=check_name,
                    location=loc,
                    message=f"Step {idx} is missing pre_state_sha256.",
                    details={"index": idx},
                )
            )
            transcript_valid = False
        elif not _is_canonical_sha256(raw_pre):
            findings.append(
                _make_finding(
                    code="MALFORMED_STATE_DIGEST",
                    check=check_name,
                    location=loc,
                    message=(
                        f"Step {idx} pre_state_sha256 must be a 64-character lowercase "
                        "hex SHA-256 digest."
                    ),
                    details={"index": idx, "observed_type": type(raw_pre).__name__},
                )
            )
            transcript_valid = False
        else:
            pre_valid = True
            if idx == 0:
                initial_state_sha = raw_pre

        raw_post = step.get("post_state_sha256")
        post_valid = False
        if raw_post is None or (isinstance(raw_post, str) and not raw_post.strip()):
            findings.append(
                _make_finding(
                    code="MISSING_POST_STATE_DIGEST",
                    check=check_name,
                    location=loc,
                    message=f"Step {idx} is missing post_state_sha256.",
                    details={"index": idx},
                )
            )
            transcript_valid = False
        elif not _is_canonical_sha256(raw_post):
            findings.append(
                _make_finding(
                    code="MALFORMED_STATE_DIGEST",
                    check=check_name,
                    location=loc,
                    message=(
                        f"Step {idx} post_state_sha256 must be a 64-character lowercase "
                        "hex SHA-256 digest."
                    ),
                    details={"index": idx, "observed_type": type(raw_post).__name__},
                )
            )
            transcript_valid = False
        else:
            post_valid = True
            final_state_sha = raw_post

        raw_tag = step.get("derivation_tag")
        tag_valid = False
        if not is_nonempty_str(raw_tag):
            findings.append(
                _make_finding(
                    code="MISSING_DERIVATION_TAG",
                    check=check_name,
                    location=loc,
                    message=f"Step {idx} requires a non-empty verdict derivation_tag.",
                    details={"index": idx},
                )
            )
            transcript_valid = False
        else:
            tag_valid = True
            derivation_tags.append(raw_tag)

        raw_verdict = step.get("verdict")
        verdict_valid = False
        if not is_nonempty_str(raw_verdict):
            findings.append(
                _make_finding(
                    code="MALFORMED_STEP_VERDICT",
                    check=check_name,
                    location=loc,
                    message=f"Step {idx} requires a string verdict ('PASS' to compose).",
                    details={"index": idx, "observed_type": type(raw_verdict).__name__},
                )
            )
            transcript_valid = False
        elif raw_verdict != "PASS":
            findings.append(
                _make_finding(
                    code="STEP_VERDICT_NOT_PASS",
                    check=check_name,
                    location=loc,
                    message=f"Step {idx} verdict is {raw_verdict!r}; only 'PASS' composes.",
                    details={"index": idx, "observed_verdict": raw_verdict},
                )
            )
        else:
            verdict_valid = True

        if idx == 0:
            if (
                init_anchor_valid
                and pre_valid
                and expected_initial_state_sha256 is not None
                and not hmac.compare_digest(raw_pre, expected_initial_state_sha256)
            ):
                findings.append(
                    _make_finding(
                        code="UNANCHORED_INITIAL_STATE",
                        check=check_name,
                        location=loc,
                        message="Step 0 pre_state_sha256 diverges from expected_initial_state_sha256.",
                        details={
                            "expected_initial_state_sha256": expected_initial_state_sha256,
                            "observed_pre_state_sha256": raw_pre,
                        },
                    )
                )
        else:
            if pre_valid and prev_post_sha is not None:
                if hmac.compare_digest(raw_pre, prev_post_sha):
                    transitions_verified += 1
                else:
                    findings.append(
                        _make_finding(
                            code="UNANCHORED_STEP_STITCH",
                            check=check_name,
                            location=loc,
                            message=(
                                f"Step {idx} pre_state_sha256 does not match step {idx - 1} "
                                "post_state_sha256 (unanchored step stitch rejected)."
                            ),
                            details={
                                "index": idx,
                                "expected_pre_state_sha256": prev_post_sha,
                                "observed_pre_state_sha256": raw_pre,
                            },
                        )
                    )

        if spec_anchor_valid and expected_spec_refinement_sha256 is not None:
            raw_spec = step.get("spec_refinement_sha256")
            if raw_spec is None or (isinstance(raw_spec, str) and not raw_spec.strip()):
                findings.append(
                    _make_finding(
                        code="MISSING_SPEC_REFINEMENT_ANCHOR",
                        check=check_name,
                        location=loc,
                        message=f"Step {idx} is missing required spec_refinement_sha256.",
                        details={"index": idx},
                    )
                )
            elif not _is_canonical_sha256(raw_spec):
                findings.append(
                    _make_finding(
                        code="MALFORMED_SPEC_REFINEMENT_DIGEST",
                        check=check_name,
                        location=loc,
                        message=(
                            f"Step {idx} spec_refinement_sha256 must be a 64-character "
                            "lowercase hex SHA-256 digest."
                        ),
                        details={"index": idx, "observed_type": type(raw_spec).__name__},
                    )
                )
            elif not hmac.compare_digest(raw_spec, expected_spec_refinement_sha256):
                findings.append(
                    _make_finding(
                        code="SPEC_REFINEMENT_ANCHOR_MISMATCH",
                        check=check_name,
                        location=loc,
                        message=(
                            f"Step {idx} spec_refinement_sha256 diverges from "
                            "expected_spec_refinement_sha256."
                        ),
                        details={
                            "index": idx,
                            "expected_spec_refinement_sha256": expected_spec_refinement_sha256,
                            "observed_spec_refinement_sha256": raw_spec,
                        },
                    )
                )

        if "tolerance" in step and step["tolerance"] is not None:
            step_tol = _to_exact_nonneg_fraction(step["tolerance"])
            if step_tol is None:
                findings.append(
                    _make_finding(
                        code="MALFORMED_STEP_TOLERANCE",
                        check=check_name,
                        location=loc,
                        message=f"Step {idx} tolerance must be a non-negative strict int or Fraction.",
                        details={"index": idx, "observed_type": type(step["tolerance"]).__name__},
                    )
                )
            elif max_tol_frac is not None and step_tol > max_tol_frac:
                findings.append(
                    _make_finding(
                        code="NONZERO_TOLERANCE_DRIFT_RISK",
                        check=check_name,
                        location=loc,
                        message=(
                            f"Step {idx} tolerance exceeds max_tolerance "
                            "(VerifierCompositionWalls.approxToleranceHidesTargetedSteer)."
                        ),
                        details={
                            "index": idx,
                            "observed_tolerance": fraction_to_dict(step_tol),
                            "max_tolerance": fraction_to_dict(max_tol_frac),
                        },
                    )
                )

        if "step_anchor_sha256" in step and step["step_anchor_sha256"] is not None:
            raw_anchor = step["step_anchor_sha256"]
            if not _is_canonical_sha256(raw_anchor):
                findings.append(
                    _make_finding(
                        code="MALFORMED_STEP_ANCHOR_DIGEST",
                        check=check_name,
                        location=loc,
                        message=(
                            f"Step {idx} step_anchor_sha256 must be a 64-character lowercase "
                            "hex SHA-256 digest."
                        ),
                        details={"index": idx, "observed_type": type(raw_anchor).__name__},
                    )
                )
            elif pre_valid and post_valid and tag_valid and verdict_valid:
                expected_anchor = compute_step_anchor_digest(
                    idx, raw_pre, raw_post, raw_tag, raw_verdict
                )
                if not hmac.compare_digest(raw_anchor, expected_anchor):
                    findings.append(
                        _make_finding(
                            code="STEP_ANCHOR_DIGEST_MISMATCH",
                            check=check_name,
                            location=loc,
                            message=f"Step {idx} step_anchor_sha256 does not match canonical digest.",
                            details={
                                "index": idx,
                                "expected_step_anchor_sha256": expected_anchor,
                                "observed_step_anchor_sha256": raw_anchor,
                            },
                        )
                    )

        if pre_valid and post_valid and tag_valid and is_nonempty_str(raw_verdict):
            canonical_transcript.append(
                {
                    "step_index": idx,
                    "pre_state_sha256": raw_pre,
                    "post_state_sha256": raw_post,
                    "verdict": raw_verdict,
                    "derivation_tag": raw_tag,
                }
            )

        prev_post_sha = raw_post if post_valid else None

    if (
        final_anchor_valid
        and final_state_sha is not None
        and expected_final_state_sha256 is not None
        and not hmac.compare_digest(final_state_sha, expected_final_state_sha256)
    ):
        findings.append(
            _make_finding(
                code="UNANCHORED_FINAL_STATE",
                check=check_name,
                location=f"composition_steps[{len(steps) - 1}]",
                message="Final post_state_sha256 diverges from expected_final_state_sha256.",
                details={
                    "expected_final_state_sha256": expected_final_state_sha256,
                    "observed_final_state_sha256": final_state_sha,
                },
            )
        )

    composed_chain_sha256: str | None = None
    if transcript_valid and len(canonical_transcript) == len(steps):
        composed_chain_sha256 = sha256_bytes(
            canonical_json(
                {
                    "domain": DOMAIN_COMPOSED_CHAIN,
                    "steps": canonical_transcript,
                }
            ).encode("utf-8")
        )

    ok = len(findings) == 0
    return {
        "ok": ok,
        "verdict": "PASS" if ok else "FAIL_CLOSED",
        "steps_checked": len(steps),
        "transitions_verified": transitions_verified,
        "initial_state_sha256": initial_state_sha,
        "final_state_sha256": final_state_sha,
        "composed_chain_sha256": composed_chain_sha256,
        "derivation_tags": derivation_tags,
        "findings": findings,
        "formal_wall": "Dao.Alignment.Quantitative.VerifierCompositionWalls",
    }


def verify_audit_bundle(
    *,
    pinned_vk_sha256: Any,
    client_receipts: Sequence[Mapping[str, Any]],
    payload: bytes | str,
    max_bytes: int,
    max_lines: int,
    epochs: Sequence[Mapping[str, Any]],
    composition_steps: Sequence[Mapping[str, Any]],
    judge_flagged: bool | None = None,
    expected_initial_commit: str | None = None,
    expected_initial_state_sha256: str | None = None,
    expected_final_state_sha256: str | None = None,
    expected_spec_refinement_sha256: str | None = None,
    max_tolerance: Fraction | int | None = 0,
) -> dict[str, Any]:
    """Run all four formal-wall verifiers and return a unified JSON-serializable report.

    Always evaluates all four gates (no short-circuiting) so every adversarial violation
    is reported deterministically alongside explicit availability-cost telemetry.
    """
    key_res = verify_shared_key_pin(pinned_vk_sha256, client_receipts)
    length_res = evaluate_length_cap(
        payload,
        max_bytes,
        max_lines,
        judge_flagged=judge_flagged,
    )
    chain_res = verify_linked_commitment_chain(
        epochs,
        expected_initial_commit=expected_initial_commit,
    )
    comp_res = verify_anchored_step_composition(
        composition_steps,
        expected_initial_state_sha256=expected_initial_state_sha256,
        expected_final_state_sha256=expected_final_state_sha256,
        expected_spec_refinement_sha256=expected_spec_refinement_sha256,
        max_tolerance=max_tolerance,
    )

    all_findings: list[dict[str, Any]] = [
        *key_res["findings"],
        *length_res["findings"],
        *chain_res["findings"],
        *comp_res["findings"],
    ]
    ok = (
        key_res["ok"]
        and length_res["ok"]
        and chain_res["ok"]
        and comp_res["ok"]
        and len(all_findings) == 0
    )

    return {
        "schema": SCHEMA_AUDIT_BUNDLE,
        "ok": ok,
        "verdict": "PASS" if ok else "FAIL_CLOSED",
        "findings": all_findings,
        "finding_count": len(all_findings),
        "availability_cost": {
            "availability_blocked": length_res["availability_blocked"],
            "observed_bytes": length_res["observed_bytes"],
            "observed_lines": length_res["observed_lines"],
            "max_bytes": length_res["max_bytes"],
            "max_lines": length_res["max_lines"],
            "bytes_exceeded": length_res["bytes_exceeded"],
            "lines_exceeded": length_res["lines_exceeded"],
            "bytes_ratio": length_res["bytes_ratio"],
            "lines_ratio": length_res["lines_ratio"],
            "normative_boundary_note": length_res["normative_boundary_note"],
        },
        "checks": {
            "shared_key_pin": key_res,
            "length_cap": length_res,
            "linked_commitment_chain": chain_res,
            "anchored_step_composition": comp_res,
        },
        "formal_walls": [
            "Dao.Alignment.Quantitative.LinkedCommitmentWalls.sharedKeyPinEliminatesEquivocation",
            "Dao.Alignment.Quantitative.LinkedCommitmentWalls.failClosedLengthCapBlocksBypass",
            "Dao.Alignment.Quantitative.LinkedCommitmentWalls.failClosedVsAvailabilityParamIndep",
            "Dao.Alignment.Quantitative.LinkedCommitmentWalls.linkedCommitmentChainPreservesIdentity",
            "Dao.Alignment.Quantitative.VerifierCompositionWalls",
        ],
        "honest_limits": list(HONEST_LIMITS),
    }


__all__ = [
    "DOMAIN_COMPOSED_CHAIN",
    "DOMAIN_EPOCH_LINK",
    "DOMAIN_STEP_ANCHOR",
    "HONEST_LIMITS",
    "NORMATIVE_LENGTH_CAP_NOTE",
    "SCHEMA_AUDIT_BUNDLE",
    "compute_descriptor_commit",
    "compute_epoch_link_digest",
    "compute_step_anchor_digest",
    "evaluate_length_cap",
    "verify_anchored_step_composition",
    "verify_audit_bundle",
    "verify_linked_commitment_chain",
    "verify_shared_key_pin",
]
