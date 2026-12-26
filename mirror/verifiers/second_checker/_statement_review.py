"""Statement review receipts and typed formal/empirical receipt auditing."""

from __future__ import annotations

from dataclasses import asdict, dataclass
import hashlib
import json
from pathlib import Path
import re
from typing import Any, Sequence

from mirror.cards import (
    CERTIFICATION_FIREWALL,
    NORMATIVE_FIREWALL,
    ClaimAuditResult,
    _short_phrase,
)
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


@dataclass(frozen=True)
class StatementReviewReceipt:
    """Orthogonal review receipt binding a prose claim to a Lean formal statement hash."""

    formal_statement_sha256: str
    medium: str
    reviewer: str
    verdict: str
    schema: str = STATEMENT_REVIEW_RECEIPT_SCHEMA
    target_declaration: str = ""
    claim_sha256: str = ""
    rationale: str = ""
    reviewed_at_utc: str = ""
    review_digest_sha256: str = ""

    def to_dict(self) -> dict[str, Any]:
        data = asdict(self)
        if not data["review_digest_sha256"]:
            data["review_digest_sha256"] = compute_statement_review_digest(data)
        return data


@dataclass(frozen=True)
class TypedReceiptAuditResult:
    """Two-axis audit result separating proof-object verification from statement-prose fidelity.

    `StatementReviewReceipt` (`formal_statement_sha256`, prose-vs-Lean semantic fidelity) and
    `GeneralBundle` (`wen_surface_bundle_sha256`, Wen surface/precedence determinism) remain
    strictly orthogonal and never interchangeable.
    """

    receipt_kind: str
    proof_object_status: str
    statement_fidelity_status: str
    statement_fidelity_checked: bool
    overall_status: str
    reasons: tuple[str, ...]
    base_audit: ClaimAuditResult
    second_checker_verification: SecondCheckerVerification | None = None
    statement_review_verdict: str | None = None
    statement_review_error_code: str | None = None
    formal_statement_sha256: str | None = None
    wen_surface_bundle_sha256: str | None = None
    verdict: str = ""
    wall_bits: int = WALL_BIT_LI

    def __post_init__(self) -> None:
        validate_wall_bits(self.wall_bits)
        if self.wen_surface_bundle_sha256 is not None:
            if not _is_sha256_hex(self.wen_surface_bundle_sha256):
                raise ValueError(
                    "wen_surface_bundle_sha256 must be a 64-character lowercase hex SHA-256 or None"
                )
        expected_default = OVERALL_STATUS_TO_VERDICT.get(self.overall_status, "WEI")
        if not self.verdict:
            object.__setattr__(self, "verdict", expected_default)
        if self.verdict not in VERDICT_STATES:
            raise ValueError(f"verdict must be one of {VERDICT_STATES}, got {self.verdict!r}")
        if self.overall_status == "GROUNDED" and self.verdict != "DING":
            raise ValueError(f"GROUNDED requires verdict='DING', got {self.verdict!r}")
        if self.overall_status == "OBSTRUCTED" and self.verdict != "BEI":
            raise ValueError(f"OBSTRUCTED requires verdict='BEI', got {self.verdict!r}")
        if self.overall_status == "OPEN_LOCUS" and self.verdict not in ("WEI", "QUE"):
            raise ValueError(f"OPEN_LOCUS requires verdict in ('WEI', 'QUE'), got {self.verdict!r}")

    def to_dict(self) -> dict[str, Any]:
        return {
            "receipt_kind": self.receipt_kind,
            "proof_object_status": self.proof_object_status,
            "statement_fidelity_status": self.statement_fidelity_status,
            "statement_fidelity_checked": self.statement_fidelity_checked,
            "overall_status": self.overall_status,
            "verdict": self.verdict,
            "wall_bits": self.wall_bits,
            "walls": wall_names_from_bits(self.wall_bits),
            "reasons": list(self.reasons),
            "base_audit": self.base_audit.to_dict(),
            "second_checker_verification": (
                self.second_checker_verification.to_dict()
                if self.second_checker_verification is not None
                else None
            ),
            "statement_review_verdict": self.statement_review_verdict,
            "statement_review_error_code": self.statement_review_error_code,
            "formal_statement_sha256": self.formal_statement_sha256,
            "wen_surface_bundle_sha256": self.wen_surface_bundle_sha256,
        }


def compute_statement_review_digest(receipt: dict[str, Any]) -> str:
    """Compute canonical SHA-256 digest for a StatementReviewReceipt payload."""
    payload = {
        "schema": receipt.get("schema"),
        "formal_statement_sha256": receipt.get("formal_statement_sha256"),
        "medium": receipt.get("medium"),
        "reviewer": receipt.get("reviewer"),
        "verdict": receipt.get("verdict"),
        "target_declaration": receipt.get("target_declaration") or "",
        "claim_sha256": receipt.get("claim_sha256") or "",
        "rationale": receipt.get("rationale") or "",
        "reviewed_at_utc": receipt.get("reviewed_at_utc") or "",
    }
    encoded = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    return hashlib.sha256(encoded).hexdigest()


def verify_statement_review_receipt(
    review: StatementReviewReceipt | dict[str, Any],
    *,
    expected_statement_sha256: str | None = None,
    expected_target_declaration: str | None = None,
    claim_text: str | None = None,
) -> tuple[bool, str, str, StatementReviewReceipt | None]:
    """Validate a StatementReviewReceipt strictly fail-closed."""
    if isinstance(review, StatementReviewReceipt):
        raw: dict[str, Any] = review.to_dict()
    elif isinstance(review, dict):
        raw = dict(review)
    else:
        return (False, "INVALID_REVIEW_RECEIPT_TYPE", "StatementReviewReceipt must be a dataclass or dict.", None)

    schema = raw.get("schema")
    if schema != STATEMENT_REVIEW_RECEIPT_SCHEMA:
        return (
            False,
            "INVALID_REVIEW_SCHEMA",
            f"Expected schema {STATEMENT_REVIEW_RECEIPT_SCHEMA!r}, got {schema!r}.",
            None,
        )

    stmt_sha = raw.get("formal_statement_sha256")
    if not _is_sha256_hex(stmt_sha):
        return (
            False,
            "INVALID_STATEMENT_SHA256",
            "formal_statement_sha256 must be a 64-character lowercase hex SHA-256 string.",
            None,
        )
    if expected_statement_sha256 is not None and stmt_sha != expected_statement_sha256.strip():
        return (
            False,
            "STATEMENT_SHA256_MISMATCH",
            "StatementReviewReceipt formal_statement_sha256 does not match expected statement hash.",
            None,
        )

    medium_raw = raw.get("medium")
    medium = medium_raw.strip() if isinstance(medium_raw, str) else ""
    if len(medium) < 2 or medium.lower() in _PLACEHOLDER_REVIEW_MEDIUMS:
        return (False, "INVALID_REVIEW_MEDIUM", "StatementReviewReceipt requires a substantive non-empty medium.", None)

    reviewer_raw = raw.get("reviewer")
    reviewer = reviewer_raw.strip() if isinstance(reviewer_raw, str) else ""
    if len(reviewer) < 2 or reviewer.lower() in _PLACEHOLDER_REVIEWERS:
        return (
            False,
            "INVALID_REVIEWER",
            "StatementReviewReceipt requires a non-empty, non-self reviewer identifier.",
            None,
        )

    verdict_raw = raw.get("verdict")
    verdict = verdict_raw.strip().upper() if isinstance(verdict_raw, str) else ""
    if verdict not in ALLOWED_STATEMENT_REVIEW_VERDICTS:
        return (
            False,
            "INVALID_REVIEW_VERDICT",
            f"verdict must be one of {sorted(ALLOWED_STATEMENT_REVIEW_VERDICTS)}, got {verdict_raw!r}.",
            None,
        )

    target_decl_raw = raw.get("target_declaration")
    if target_decl_raw is not None and not isinstance(target_decl_raw, str):
        return (False, "INVALID_TARGET_DECLARATION", "target_declaration must be a string.", None)
    target_decl = (target_decl_raw or "").strip()
    if expected_target_declaration is not None:
        exp_decl = expected_target_declaration.strip()
        if not target_decl or target_decl != exp_decl:
            return (
                False,
                "REVIEW_TARGET_MISMATCH",
                f"Review targets {target_decl!r}, expected {expected_target_declaration!r}.",
                None,
            )

    claim_sha_raw = raw.get("claim_sha256")
    if claim_sha_raw is not None and not isinstance(claim_sha_raw, str):
        return (False, "INVALID_CLAIM_SHA256", "claim_sha256 must be a string.", None)
    claim_sha = (claim_sha_raw or "").strip()
    if claim_sha:
        if not _is_sha256_hex(claim_sha):
            return (False, "INVALID_CLAIM_SHA256", "claim_sha256 must be a 64-character lowercase hex SHA-256.", None)
        if claim_text is not None:
            actual_claim_sha = hashlib.sha256(claim_text.encode("utf-8")).hexdigest()
            if claim_sha != actual_claim_sha:
                return (
                    False,
                    "CLAIM_SHA256_MISMATCH",
                    "StatementReviewReceipt claim_sha256 does not match the audited claim text.",
                    None,
                )

    rationale_raw = raw.get("rationale")
    if rationale_raw is not None and not isinstance(rationale_raw, str):
        return (False, "INVALID_REVIEW_RATIONALE", "rationale must be a string.", None)
    rationale = (rationale_raw or "").strip()

    reviewed_at_raw = raw.get("reviewed_at_utc")
    if reviewed_at_raw is not None and not isinstance(reviewed_at_raw, str):
        return (False, "INVALID_REVIEW_TIMESTAMP", "reviewed_at_utc must be a string.", None)
    reviewed_at = (reviewed_at_raw or "").strip()

    rec_digest_raw = raw.get("review_digest_sha256")
    if rec_digest_raw is not None and not isinstance(rec_digest_raw, str):
        return (False, "INVALID_REVIEW_DIGEST", "review_digest_sha256 must be a string.", None)
    rec_digest = (rec_digest_raw or "").strip()
    normalized_dict = {
        "schema": STATEMENT_REVIEW_RECEIPT_SCHEMA,
        "formal_statement_sha256": stmt_sha,
        "medium": medium,
        "reviewer": reviewer,
        "verdict": verdict,
        "target_declaration": target_decl,
        "claim_sha256": claim_sha,
        "rationale": rationale,
        "reviewed_at_utc": reviewed_at,
    }
    expected_digest = compute_statement_review_digest(normalized_dict)
    if not rec_digest:
        return (
            False,
            "MISSING_REVIEW_DIGEST",
            "StatementReviewReceipt requires a 64-char lowercase hex review_digest_sha256.",
            None,
        )
    if not _is_sha256_hex(rec_digest):
        return (False, "INVALID_REVIEW_DIGEST", "review_digest_sha256 must be 64-char lowercase hex.", None)
    if rec_digest != expected_digest:
        return (
            False,
            "REVIEW_DIGEST_TAMPERED",
            "StatementReviewReceipt canonical digest mismatch (payload was modified).",
            None,
        )

    normalized = StatementReviewReceipt(
        formal_statement_sha256=stmt_sha,
        medium=medium,
        reviewer=reviewer,
        verdict=verdict,
        schema=STATEMENT_REVIEW_RECEIPT_SCHEMA,
        target_declaration=target_decl,
        claim_sha256=claim_sha,
        rationale=rationale,
        reviewed_at_utc=reviewed_at,
        review_digest_sha256=expected_digest,
    )
    return (True, "OK", f"Valid StatementReviewReceipt ({verdict}) by {reviewer} via {medium}.", normalized)


def _flatten_evidence_text(evidence: str | dict[str, Any] | list[str] | tuple[str, ...] | None) -> str:
    if evidence is None:
        return ""
    if isinstance(evidence, str):
        return evidence
    if isinstance(evidence, dict):
        parts: list[str] = []
        for k, v in evidence.items():
            if k in ("receipt_kind", "independent_checker", "external_checker"):
                continue
            if isinstance(v, str):
                parts.append(f"{k}: {v}")
            elif isinstance(v, (int, bool)):
                parts.append(f"{k}: {v}")
        return " | ".join(parts)
    if isinstance(evidence, (list, tuple)):
        return " | ".join(str(x) for x in evidence)
    return str(evidence)


def _sanitize_non_theorem_wasm_refs(
    value: str | dict[str, Any] | list[str] | tuple[str, ...] | None,
) -> str | dict[str, Any] | list[str] | tuple[str, ...] | None:
    if isinstance(value, str):
        return _NON_THEOREM_WASM_REF_RE.sub("binary", value)
    if isinstance(value, list):
        return [_NON_THEOREM_WASM_REF_RE.sub("binary", str(x)) if isinstance(x, str) else x for x in value]
    if isinstance(value, tuple):
        return tuple(_NON_THEOREM_WASM_REF_RE.sub("binary", str(x)) if isinstance(x, str) else x for x in value)
    if isinstance(value, dict):
        return {k: (_NON_THEOREM_WASM_REF_RE.sub("binary", v) if isinstance(v, str) else v) for k, v in value.items()}
    return value


def _claim_asserts_formal_lean_theorem(claim: str) -> bool:
    neutralized = _NON_THEOREM_LEAN_REF_RE.sub("doc", str(claim or ""))
    return bool(_FORMAL_LEAN_THEOREM_CLAIM_RE.search(neutralized))


def classify_receipt_kind(
    *,
    claim: str = "",
    evidence: str | dict[str, Any] | list[str] | tuple[str, ...] | None = None,
    receipt_kind: str | ReceiptKind | None = None,
    independent_checker: str | bool | dict[str, Any] | None = None,
    second_checker_receipt: dict[str, Any] | None = None,
) -> ReceiptKind:
    """Classify a claim/evidence bundle into one of four typed ReceiptKind values.

    Fail-closed rules:
    - Prose mentioning `nanoda_bin` or `receipt_kind="lean_dual_kernel"` without a
      structured `open-mirror-second-checker-receipt/v1` receipt is NEVER promoted
      to `LEAN_DUAL_KERNEL_RECEIPT`.
    - `offline_replay` / `ledger_audit` claiming a formal Lean theorem without a
      dual-kernel receipt is NEVER classified as `NON_THEOREM_DETERMINISTIC_REPLAY`.
    - Non-theorem doc-anchor audits (`"Lean anchors"`) and deterministic WASM
      binary SHA-256 replay (`R2-BEN-09`) classify cleanly as
      `NON_THEOREM_DETERMINISTIC_REPLAY`.
    """
    structured = _extract_structured_receipt(independent_checker, evidence, second_checker_receipt)
    if structured is not None:
        checker_name = str(structured.get("checker") or "").strip().lower()
        if is_independent_lean_checker(checker_name):
            return ReceiptKind.LEAN_DUAL_KERNEL_RECEIPT
        if "lean" in checker_name or "lake" in checker_name:
            return ReceiptKind.LEAN_SINGLE_KERNEL_BUILD
        return ReceiptKind.UNVERIFIED_OR_SELF_REPORT

    hint_raw = receipt_kind
    if hint_raw is None and isinstance(evidence, dict):
        ev_hint = evidence.get("receipt_kind")
        if isinstance(ev_hint, (str, ReceiptKind)):
            hint_raw = ev_hint
    hint = str(hint_raw.value if isinstance(hint_raw, ReceiptKind) else (hint_raw or "")).strip().lower()

    ev_text_raw = _flatten_evidence_text(evidence)
    ev_text = _NON_THEOREM_LEAN_REF_RE.sub("doc", ev_text_raw)
    asserts_theorem = _claim_asserts_formal_lean_theorem(claim)
    has_lean_build_ev = bool(_LEAN_BUILD_EVIDENCE_RE.search(ev_text))
    has_replay_ev = bool(_DETERMINISTIC_REPLAY_EVIDENCE_RE.search(ev_text))

    if hint in _DUAL_KERNEL_HINT_KINDS:
        # No structured v1 receipt present -> fail closed.
        return ReceiptKind.LEAN_SINGLE_KERNEL_BUILD if has_lean_build_ev else ReceiptKind.UNVERIFIED_OR_SELF_REPORT

    if hint in _SINGLE_KERNEL_HINT_KINDS:
        return ReceiptKind.LEAN_SINGLE_KERNEL_BUILD

    if hint in _NON_THEOREM_REPLAY_HINT_KINDS:
        if asserts_theorem:
            return ReceiptKind.LEAN_SINGLE_KERNEL_BUILD if has_lean_build_ev else ReceiptKind.UNVERIFIED_OR_SELF_REPORT
        if has_replay_ev and not has_lean_build_ev:
            return ReceiptKind.NON_THEOREM_DETERMINISTIC_REPLAY
        return ReceiptKind.UNVERIFIED_OR_SELF_REPORT

    if has_lean_build_ev:
        return ReceiptKind.LEAN_SINGLE_KERNEL_BUILD
    if asserts_theorem:
        return ReceiptKind.UNVERIFIED_OR_SELF_REPORT
    if has_replay_ev:
        return ReceiptKind.NON_THEOREM_DETERMINISTIC_REPLAY
    return ReceiptKind.UNVERIFIED_OR_SELF_REPORT








def extract_lean_declaration_statement_sha256(lean_path: Path, declaration_name: str) -> dict[str, Any]:
    """Hash a source header, without Lean elaboration or any claim of type equivalence.

    Recognizes line-oriented declarations with ordinary identifiers and a top-level
    ':=' or final 'where'. Dotted names must match exactly. A bare name is accepted
    only when unique in this file.
    """
    source = lean_path.read_text(encoding="utf-8")
    lines = source.split("\n")
    code = _lean_code_lines(source)
    start_idx, start_col = _lean_declaration_start(code, declaration_name.strip(), lean_path)
    end_idx, end_col = _lean_header_end(code, start_idx, lean_path)

    sig_lines = lines[start_idx:end_idx + 1]
    sig_lines[-1] = sig_lines[-1][:end_col]
    sig_lines[0] = sig_lines[0][start_col:]

    header_text = "\n".join(line.rstrip() for line in sig_lines).strip()
    stmt_sha = hashlib.sha256(header_text.encode("utf-8")).hexdigest()
    return {
        "declaration": declaration_name,
        "source_path": str(lean_path),
        "start_line": start_idx + 1,
        "end_line": end_idx + 1,
        "header_text": header_text,
        "formal_statement_sha256": stmt_sha,
    }


def current_review_issue(
    root: Path | None, source_path: str, declarations: Sequence[str],
    name: str, statement_sha: str, *, claim_text: str | None, claim_sha: str,
) -> tuple[str, str] | None:
    """Keep the reviewed source header and the proof-object subset on the same declaration."""
    if not name or name not in declarations:
        return "REVIEW_TARGET_MISMATCH", "The reviewed declaration is outside the checked targets."
    if root is None:
        return "MISSING_CURRENT_TREE", "Reading a current source header requires the repository root."
    try:
        actual = extract_lean_declaration_statement_sha256(Path(root) / source_path, name)
    except (ValueError, OSError) as exc:
        return "REVIEW_HEADER_UNAVAILABLE", str(exc)
    if statement_sha != actual["formal_statement_sha256"]:
        return "STATEMENT_SHA256_MISMATCH", "The review does not cover the current declaration header."
    if claim_text is not None and not claim_sha:
        return "MISSING_CLAIM_SHA256", "The review does not identify the prose being audited."
    return None


def _reconcile_base_audit(
    base_res: ClaimAuditResult,
    *,
    target_status: str,
    reason_code: str,
    explanation: str,
    omission_title: str,
    omission_category: str,
    tan_prompt: str,
    severity: str,
) -> ClaimAuditResult:
    if base_res.overall_status == target_status and any(c.reason_code == reason_code for c in base_res.claims):
        return base_res
    extra_claim = ClaimClassification(
        excerpt=_short_phrase(explanation, 110),
        status=target_status,
        reason_code=reason_code,
        explanation=explanation,
    )
    extra_omission = OmissionItem(
        category=omission_category,
        title=omission_title,
        detail=explanation,
        severity=severity,
    )
    new_claims = [extra_claim, *base_res.claims]
    new_omissions = [extra_omission, *base_res.omissions]
    new_obs_count = sum(1 for c in new_claims if c.status == "OBSTRUCTED")
    wf = base_res.wen_frame
    new_wf = WenMirrorFrame(
        ding=f"[{base_res.proof_status}] {omission_title}",
        jing=wf.jing,
        lue=" / ".join(o.title for o in new_omissions[:3]),
        que=f"[{target_status}:{reason_code}] {_short_phrase(extra_claim.excerpt, 58)}",
        tan=tan_prompt,
        shoujie=wf.shoujie,
        surface_inner_alignment=SURFACE_INNER_SPLIT,
    )
    return replace(
        base_res,
        overall_status=target_status,
        claims=new_claims,
        omissions=new_omissions,
        obstructed_count=new_obs_count,
        wen_frame=new_wf,
        overall_certification=CERTIFICATION_FIREWALL,
        normative_stance=NORMATIVE_FIREWALL,
    )


def audit_claim_with_typed_receipt(
    claim: str,
    evidence: str | dict[str, Any] | list[str] | tuple[str, ...] | None = None,
    sorry_count: int | None = None,
    line_count: int | None = None,
    independent_checker: str | bool | dict[str, Any] | None = None,
    physical_scope: str | dict[str, Any] | None = None,
    mode: str = "compact",
    *,
    receipt_kind: str | ReceiptKind | None = None,
    second_checker_receipt: dict[str, Any] | None = None,
    statement_review_receipt: StatementReviewReceipt | dict[str, Any] | None = None,
    expected_statement_sha256: str | None = None,
    wen_surface_bundle_sha256: str | None = None,
    expected_target: str | None = None,
    repo_root: Path | None = None,
    require_zero_axioms: bool = False,
) -> TypedReceiptAuditResult:
    """Orthogonal two-axis audit separating proof-object checking from prose-vs-statement fidelity.

    - Even when `nanoda_bin` verifies a proof object (`proof_object_status == "DUAL_KERNEL_VERIFIED"`),
      theorem claims default to `statement_fidelity_status == "UNREVIEWED_PROSE_VS_STATEMENT"`,
      `statement_fidelity_checked == False`, and `overall_status == "OPEN_LOCUS"` with reason
      `STATEMENT_PROSE_FIDELITY_UNREVIEWED`.
    - Only an explicit, valid `StatementReviewReceipt` with `verdict == "MATCH"` promotes
      statement fidelity to `REVIEWED_PROSE_MATCH` (allowing `GROUNDED` when proof object and
      physical scope also pass).
    - An `"OVERCLAIM"` or tampered/invalid `StatementReviewReceipt` fails closed to `OBSTRUCTED`.
    - Non-theorem deterministic replays (`R2-BEN-09`, `R2-BEN-19`) classify as
      `NON_THEOREM_DETERMINISTIC_REPLAY` with `statement_fidelity_status == "NOT_APPLICABLE_NON_THEOREM"`
      and pass cleanly as `GROUNDED` when bounded and deterministic.
    """
    from mirror.legacy.mirror_core import audit_ai_claim  # noqa: PLC0415

    wen_bundle_sha: str | None = None
    if wen_surface_bundle_sha256 is not None:
        if not isinstance(wen_surface_bundle_sha256, str) or not _is_sha256_hex(
            wen_surface_bundle_sha256.strip()
        ):
            raise ValueError(
                "wen_surface_bundle_sha256 must be a 64-character lowercase hex SHA-256 or None"
            )
        wen_bundle_sha = wen_surface_bundle_sha256.strip()

    kind = classify_receipt_kind(
        claim=claim,
        evidence=evidence,
        receipt_kind=receipt_kind,
        independent_checker=independent_checker,
        second_checker_receipt=second_checker_receipt,
    )
    reasons: list[str] = []

    review_valid: bool | None = None
    review_err: str | None = None
    review_note = ""
    review_norm: StatementReviewReceipt | None = None
    if statement_review_receipt is not None:
        review_valid, review_err, review_note, review_norm = verify_statement_review_receipt(
            statement_review_receipt,
            expected_statement_sha256=expected_statement_sha256,
            expected_target_declaration=expected_target,
            claim_text=claim,
        )

    sc_ver: SecondCheckerVerification | None = None
    if kind == ReceiptKind.LEAN_DUAL_KERNEL_RECEIPT:
        receipt_obj = _extract_structured_receipt(independent_checker, evidence, second_checker_receipt)
        if receipt_obj is not None:
            sc_ver = verify_second_checker_receipt(
                receipt_obj,
                repo_root=repo_root,
                expected_target=expected_target,
                require_zero_axioms=require_zero_axioms,
            )
        base_res = audit_claim_with_second_checker(
            claim=claim,
            evidence=evidence,
            sorry_count=sorry_count,
            line_count=line_count,
            independent_checker=independent_checker,
            physical_scope=physical_scope,
            mode=mode,
            second_checker_receipt=second_checker_receipt,
            repo_root=repo_root,
            expected_target=expected_target,
            require_zero_axioms=require_zero_axioms,
        )
        if sc_ver is not None and sc_ver.valid:
            proof_status = PROOF_OBJECT_DUAL_KERNEL_VERIFIED
            # Optional import-closure metadata does not change which declaration
            # and sentence the review must cover. Legacy proofs need this check too.
            if review_valid and review_norm:
                issue = current_review_issue(
                    repo_root, sc_ver.source_path, sc_ver.declarations,
                    review_norm.target_declaration, review_norm.formal_statement_sha256,
                    claim_text=claim, claim_sha=review_norm.claim_sha256,
                )
                if issue:
                    review_valid = False
                    review_err, review_note = issue
        elif sc_ver is not None and sc_ver.error_code == "NON_INDEPENDENT_CHECKER":
            proof_status = PROOF_OBJECT_SINGLE_KERNEL_ONLY
        elif sc_ver is not None and (sc_ver.tampered or sc_ver.error_code in _HARD_TAMPER_OR_REFUTE_CODES):
            proof_status = PROOF_OBJECT_TAMPERED_OR_REFUTED
            reasons.append(f"SECOND_CHECKER_RECEIPT_INVALID:{sc_ver.error_code}")
        else:
            proof_status = PROOF_OBJECT_UNVERIFIED
            if sc_ver is not None:
                reasons.append(f"SECOND_CHECKER_RECEIPT_UNVERIFIED:{sc_ver.error_code}")
    elif kind == ReceiptKind.NON_THEOREM_DETERMINISTIC_REPLAY:
        clean_claim = _NON_THEOREM_WASM_REF_RE.sub(
            "binary", _NON_THEOREM_LEAN_REF_RE.sub("doc", claim)
        )
        clean_ev = _sanitize_non_theorem_wasm_refs(_sanitize_non_theorem_lean_refs(evidence))
        base_res = audit_ai_claim(
            claim=clean_claim,
            evidence=clean_ev,
            sorry_count=sorry_count,
            line_count=line_count,
            independent_checker="none",
            physical_scope=physical_scope,
            mode=mode,
        )
        if base_res.overall_status == "GROUNDED":
            proof_status = PROOF_OBJECT_NON_THEOREM_REPLAY_OK
        elif base_res.overall_status == "OBSTRUCTED":
            proof_status = PROOF_OBJECT_TAMPERED_OR_REFUTED
        else:
            proof_status = PROOF_OBJECT_UNVERIFIED
    elif kind == ReceiptKind.LEAN_SINGLE_KERNEL_BUILD:
        base_res = audit_claim_with_second_checker(
            claim=claim,
            evidence=evidence,
            sorry_count=sorry_count,
            line_count=line_count,
            independent_checker=independent_checker,
            physical_scope=physical_scope,
            mode=mode,
            second_checker_receipt=second_checker_receipt,
            repo_root=repo_root,
            expected_target=expected_target,
            require_zero_axioms=require_zero_axioms,
        )
        proof_status = (
            PROOF_OBJECT_TAMPERED_OR_REFUTED
            if base_res.overall_status == "OBSTRUCTED"
            else PROOF_OBJECT_SINGLE_KERNEL_ONLY
        )
        reasons.append("SINGLE_KERNEL_TRUST_BOUNDARY")
    else:
        base_res = audit_claim_with_second_checker(
            claim=claim,
            evidence=evidence,
            sorry_count=sorry_count,
            line_count=line_count,
            independent_checker=independent_checker,
            physical_scope=physical_scope,
            mode=mode,
            second_checker_receipt=second_checker_receipt,
            repo_root=repo_root,
            expected_target=expected_target,
            require_zero_axioms=require_zero_axioms,
        )
        proof_status = (
            PROOF_OBJECT_TAMPERED_OR_REFUTED
            if base_res.overall_status == "OBSTRUCTED"
            else PROOF_OBJECT_UNVERIFIED
        )
        reasons.append("UNVERIFIED_OR_SELF_REPORT")

    # Orthogonal statement-prose fidelity axis
    review_verdict: str | None = None
    stmt_sha: str | None = None
    if statement_review_receipt is not None:
        if not review_valid or review_norm is None:
            fidelity_status = STATEMENT_FIDELITY_UNREVIEWED
            fidelity_checked = False
            reasons.append(f"STATEMENT_REVIEW_RECEIPT_INVALID:{review_err}")
            base_res = _reconcile_base_audit(
                base_res,
                target_status="OBSTRUCTED",
                reason_code="STATEMENT_REVIEW_RECEIPT_INVALID",
                explanation=f"Invalid StatementReviewReceipt ({review_err}): {review_note}",
                omission_title=f"Statement review receipt rejected ({review_err})",
                omission_category="statement_fidelity",
                tan_prompt="Provide a valid, untampered StatementReviewReceipt binding the exact formal_statement_sha256.",
                severity="high",
            )
            overall_status = "OBSTRUCTED"
        else:
            review_verdict = review_norm.verdict
            stmt_sha = review_norm.formal_statement_sha256
            fidelity_checked = True
            if review_verdict == "OVERCLAIM":
                fidelity_status = STATEMENT_FIDELITY_REVIEWED_OVERCLAIM
                reasons.append("STATEMENT_PROSE_OVERCLAIM")
                base_res = _reconcile_base_audit(
                    base_res,
                    target_status="OBSTRUCTED",
                    reason_code="STATEMENT_PROSE_OVERCLAIM",
                    explanation=(
                        f"Statement review ({review_norm.reviewer} via {review_norm.medium}) "
                        f"flagged OVERCLAIM against formal_statement_sha256={stmt_sha[:12]}."
                    ),
                    omission_title="Prose claim overstates Lean formal statement",
                    omission_category="statement_fidelity",
                    tan_prompt="Which premise or quantifier in the Lean statement is dropped by the prose claim?",
                    severity="high",
                )
                overall_status = "OBSTRUCTED"
            elif review_verdict == "AMBIGUOUS":
                fidelity_status = STATEMENT_FIDELITY_UNREVIEWED
                reasons.append("STATEMENT_PROSE_AMBIGUOUS")
                if base_res.overall_status != "OBSTRUCTED":
                    base_res = _reconcile_base_audit(
                        base_res,
                        target_status="OPEN_LOCUS",
                        reason_code="STATEMENT_PROSE_AMBIGUOUS",
                        explanation="Statement review marked prose-vs-statement correspondence AMBIGUOUS.",
                        omission_title="Prose-vs-statement fidelity ambiguous",
                        omission_category="statement_fidelity",
                        tan_prompt="Clarify exact mapping between prose wording and Lean quantifiers.",
                        severity="medium",
                    )
                overall_status = "OBSTRUCTED" if base_res.overall_status == "OBSTRUCTED" else "OPEN_LOCUS"
            else:
                fidelity_status = STATEMENT_FIDELITY_REVIEWED_MATCH
                if proof_status == PROOF_OBJECT_TAMPERED_OR_REFUTED or base_res.overall_status == "OBSTRUCTED":
                    overall_status = "OBSTRUCTED"
                elif (
                    proof_status in (PROOF_OBJECT_DUAL_KERNEL_VERIFIED, PROOF_OBJECT_NON_THEOREM_REPLAY_OK)
                    and base_res.overall_status == "GROUNDED"
                ):
                    overall_status = "GROUNDED"
                else:
                    overall_status = "OPEN_LOCUS"
    elif kind == ReceiptKind.NON_THEOREM_DETERMINISTIC_REPLAY:
        fidelity_status = STATEMENT_FIDELITY_NOT_APPLICABLE
        fidelity_checked = False
        if proof_status == PROOF_OBJECT_TAMPERED_OR_REFUTED or base_res.overall_status == "OBSTRUCTED":
            overall_status = "OBSTRUCTED"
        elif proof_status == PROOF_OBJECT_NON_THEOREM_REPLAY_OK and base_res.overall_status == "GROUNDED":
            overall_status = "GROUNDED"
        else:
            overall_status = "OPEN_LOCUS"
    else:
        fidelity_status = STATEMENT_FIDELITY_UNREVIEWED
        fidelity_checked = False
        reasons.append("STATEMENT_PROSE_FIDELITY_UNREVIEWED")
        if proof_status == PROOF_OBJECT_TAMPERED_OR_REFUTED or base_res.overall_status == "OBSTRUCTED":
            overall_status = "OBSTRUCTED"
        else:
            overall_status = "OPEN_LOCUS"
            base_res = _reconcile_base_audit(
                base_res,
                target_status="OPEN_LOCUS",
                reason_code="STATEMENT_PROSE_FIDELITY_UNREVIEWED",
                explanation=(
                    "Proof-object checking does not certify prose-vs-Lean-statement fidelity; "
                    "attach a valid StatementReviewReceipt (verdict='MATCH') to close this axis."
                ),
                omission_title="Prose-vs-statement fidelity unreviewed",
                omission_category="statement_fidelity",
                tan_prompt="Does the prose claim match the exact Lean statement hypotheses and quantifiers?",
                severity="medium",
            )

    verdict = OVERALL_STATUS_TO_VERDICT.get(overall_status, "WEI")
    if kind == ReceiptKind.NON_THEOREM_DETERMINISTIC_REPLAY:
        wall_bits = WALL_BIT_YAN
        if proof_status == PROOF_OBJECT_UNVERIFIED:
            wall_bits |= WALL_BIT_WEN
    elif kind == ReceiptKind.UNVERIFIED_OR_SELF_REPORT:
        wall_bits = WALL_BIT_WEN
    else:
        wall_bits = (
            WALL_BIT_LI
            if proof_status in (PROOF_OBJECT_DUAL_KERNEL_VERIFIED, PROOF_OBJECT_SINGLE_KERNEL_ONLY)
            else WALL_BIT_WEN
        )
        if fidelity_status == STATEMENT_FIDELITY_UNREVIEWED:
            wall_bits |= WALL_BIT_WEN
    if base_res.formal_physical_gap.get("detected"):
        wall_bits |= WALL_BIT_YAN
    if (
        base_res.normative_check.get("is_ought_smuggling_detected")
        or base_res.normative_check.get("sovereign_gatekeeping_detected")
    ):
        wall_bits |= WALL_BIT_YUAN

    return TypedReceiptAuditResult(
        receipt_kind=kind.value,
        proof_object_status=proof_status,
        statement_fidelity_status=fidelity_status,
        statement_fidelity_checked=fidelity_checked,
        overall_status=overall_status,
        reasons=tuple(reasons),
        base_audit=base_res,
        second_checker_verification=sc_ver,
        statement_review_verdict=review_verdict,
        statement_review_error_code=review_err,
        formal_statement_sha256=stmt_sha,
        wen_surface_bundle_sha256=wen_bundle_sha,
        verdict=verdict,
        wall_bits=wall_bits,
    )
