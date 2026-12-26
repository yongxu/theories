"""Multi-domain claim evaluator and deterministic citation verifier (Track 2A).

Pure Python 3.11+ standard library only.
Zero floating-point math or literals. Zero bare assert statements.
Does not import any of the six SHA-256 frozen modules.

Architecture:
- Parallel domain obligations (no mutually-exclusive `receipt_kind` routing!):
  1. Explicit `asserted_digests` (`[{path, sha256}]`) checked deterministically
     against disk; 64-hex digests in free prose produce advisory notes only.
  2. Empirical `EvidencePacket` (conflicts, freeze locks, withheld private files,
     missing `status.json` with `RESULTS.md` preserved).
  3. Formal `EvidencePacket` (bare checker string -> `SUPPLIED_UNVERIFIED`,
     unsigned receipt -> `DIGEST_CONSISTENT`/`CALLER_DECLARED`, never `GROUNDED`).
  4. Track 2A exact deterministic citation fast-path (`generate_citation` /
     `verify_citation_text`): `SATISFIED`/`DING` ONLY on exact match with zero
     conflicts, intact freeze locks, and verified backing (zero LLM).
  5. Track 2B isolated asymmetric semantic review (`off` | `cached` | `live`).
  6. Explicit `normative_alternatives` -> `NORMATIVE_OPEN / YUAN` (zero regex).
- All findings reduce through `mirror.contracts.reduce_findings`.
"""

from __future__ import annotations

from dataclasses import dataclass, replace
import hashlib
import os
from pathlib import Path
import re
from typing import Any, Callable, Mapping, Sequence

from mirror.contracts import (
    CheckState,
    EvidenceStanding,
    Finding,
    Verdict,
    canonical_sha256,
    reduce_findings,
)
from mirror.verifiers.evidence_packet import (
    EVIDENCE_PACKET_SCHEMA,
    FORMAL_PATH_UNRESOLVABLE,
    EvidencePacket,
    acquire_empirical_packet,
    acquire_formal_packet,
)
from mirror.verifiers.receipt_adapters import NANODA_V3_CONTRADICTED_REASON_CODES
from mirror.legacy.semantic_review import (
    SemanticReviewCache,
    build_review_input,
    receipt_to_findings,
    run_local_cli_reviewer,
    validate_semantic_receipt,
)

CITATION_SCHEMA = "open-mirror-citation/v1"
_PROSE_SHA256_RE = re.compile(r"\b[0-9a-fA-F]{64}\b")
_EXACT_SHA256_RE = re.compile(r"^[0-9a-fA-F]{64}$")
_READ_CHUNK_BYTES = 65536


def _default_repo_root() -> Path:
    return Path(__file__).resolve().parents[2]


def _clean_anchor_path(raw: str) -> str:
    cleaned = str(raw).strip()
    if cleaned.startswith("HEAD:"):
        cleaned = cleaned[len("HEAD:"):]
    if "#" in cleaned:
        cleaned = cleaned.split("#", 1)[0]
    return cleaned.strip()


def _normalize_ws(text: str) -> str:
    return " ".join(text.split())


def _sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(_READ_CHUNK_BYTES)
            if not chunk:
                break
            digest.update(chunk)
    return digest.hexdigest()


def _is_safe_rel_path(raw: str) -> bool:
    if not raw or raw.startswith("/") or raw.startswith("\\"):
        return False
    parts = Path(raw.replace("\\", "/")).parts
    return ".." not in parts


def _map_packet_evidence(evidence: str) -> EvidenceStanding:
    low = (evidence or "").strip().lower()
    if low == "verified":
        return EvidenceStanding.VERIFIED
    if low == "caller_declared":
        return EvidenceStanding.CALLER_DECLARED
    if low == "ai_reviewed":
        return EvidenceStanding.AI_REVIEWED
    if low == "conflict":
        return EvidenceStanding.CONFLICT
    return EvidenceStanding.NONE


def _render_citation_text(record: CitationRecord) -> str:
    if record.kind == "empirical":
        parts = [
            f"[Empirical Citation] {record.experiment_id or record.target}",
            f"verdict={record.overall_verdict or 'UNKNOWN'}",
            f"standing={record.standing or 'UNKNOWN'}",
            f"source_conflict={str(record.source_conflict).lower()}",
            f"freeze_ok={str(record.freeze_ok).lower() if record.freeze_ok is not None else 'none'}",
        ]
        if record.public_only:
            parts.append("public_only=true")
        if record.selected_gate is not None:
            g = record.selected_gate
            ratio = ""
            if g.get("numerator") is not None and g.get("denominator") is not None:
                ratio = f"({g['numerator']}/{g['denominator']})"
            elif g.get("exact_value"):
                ratio = f"({g['exact_value']})"
            parts.append(f"gate={g['name']}:{g.get('verdict') or 'RECORDED'}{ratio}")
        errata_str = ",".join(record.errata_addenda) if record.errata_addenda else "none"
        caveats_str = "; ".join(record.declared_caveats) if record.declared_caveats else "none"
        parts.append(f"errata={errata_str}")
        parts.append(f"caveats={caveats_str}")
        return " | ".join(parts)

    axioms_str = ",".join(record.axioms_observed) if record.axioms_observed else "none"
    return " | ".join([
        f"[Formal Citation] {record.declaration or record.target}",
        f"proof_standing={record.proof_standing or 'SUPPLIED_UNVERIFIED'}",
        f"axioms={axioms_str}",
        f"source_bound={str(record.source_bound).lower()}",
        f"export_bound={str(record.export_bound).lower()}",
        f"live_rechecked={str(record.live_rechecked).lower()}",
    ])


@dataclass(frozen=True)
class CitationRecord:
    """Closed deterministic citation record derived from an EvidencePacket."""

    schema: str
    kind: str  # "empirical" | "formal"
    target: str
    anchor_paths: tuple[str, ...]
    experiment_id: str | None
    standing: str | None
    overall_verdict: str | None
    source_conflict: bool
    freeze_ok: bool | None
    public_only: bool
    selected_gate: dict[str, Any] | None
    declared_caveats: tuple[str, ...]
    errata_addenda: tuple[str, ...]
    declaration: str | None
    proof_standing: str | None
    axioms_observed: tuple[str, ...]
    source_bound: bool
    export_bound: bool
    live_rechecked: bool
    packet_sha256: str
    citation_sha256: str

    def body_dict(self) -> dict[str, Any]:
        return {
            "schema": self.schema,
            "kind": self.kind,
            "target": self.target,
            "anchor_paths": list(self.anchor_paths),
            "experiment_id": self.experiment_id,
            "standing": self.standing,
            "overall_verdict": self.overall_verdict,
            "source_conflict": self.source_conflict,
            "freeze_ok": self.freeze_ok,
            "public_only": self.public_only,
            "selected_gate": self.selected_gate,
            "declared_caveats": list(self.declared_caveats),
            "errata_addenda": list(self.errata_addenda),
            "declaration": self.declaration,
            "proof_standing": self.proof_standing,
            "axioms_observed": list(self.axioms_observed),
            "source_bound": self.source_bound,
            "export_bound": self.export_bound,
            "live_rechecked": self.live_rechecked,
            "packet_sha256": self.packet_sha256,
        }

    def to_dict(self) -> dict[str, Any]:
        out = self.body_dict()
        out["citation_sha256"] = self.citation_sha256
        return out


@dataclass(frozen=True)
class CitationBundle:
    """Generated Track 2A citation record, rendered text, and source packet."""

    record: CitationRecord
    rendered_text: str
    packet: EvidencePacket
    freeze_spec_checked: str | None = None
    drifted_files: tuple[dict[str, Any], ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {
            "record": self.record.to_dict(),
            "rendered_text": self.rendered_text,
            "freeze_spec_checked": self.freeze_spec_checked,
            "drifted_files": [dict(item) for item in self.drifted_files],
            "packet": self.packet.to_dict(),
        }


@dataclass(frozen=True)
class CitationVerification:
    """Result of deterministic Track 2A verification against a live EvidencePacket."""

    matched: bool
    state: CheckState
    reason_code: str
    verdict: Verdict
    zone: str
    evidence: EvidenceStanding
    silent_clear: bool
    expected_text: str
    packet: EvidencePacket | None
    finding: Finding

    def to_dict(self) -> dict[str, Any]:
        return {
            "matched": self.matched,
            "state": self.state.value,
            "reason_code": self.reason_code,
            "verdict": self.verdict.value,
            "zone": self.zone,
            "evidence": self.evidence.value,
            "silent_clear": self.silent_clear,
            "expected_text": self.expected_text,
            "packet_sha256": self.packet.packet_sha256 if self.packet is not None else None,
            "finding": self.finding.to_dict(),
        }


def _seal_citation_record(
    *,
    kind: str,
    target: str,
    anchor_paths: tuple[str, ...],
    experiment_id: str | None = None,
    standing: str | None = None,
    overall_verdict: str | None = None,
    source_conflict: bool = False,
    freeze_ok: bool | None = None,
    public_only: bool = False,
    selected_gate: dict[str, Any] | None = None,
    declared_caveats: tuple[str, ...] = (),
    errata_addenda: tuple[str, ...] = (),
    declaration: str | None = None,
    proof_standing: str | None = None,
    axioms_observed: tuple[str, ...] = (),
    source_bound: bool = False,
    export_bound: bool = False,
    live_rechecked: bool = False,
    packet_sha256: str,
) -> CitationRecord:
    prelim = CitationRecord(
        schema=CITATION_SCHEMA,
        kind=kind,
        target=target,
        anchor_paths=anchor_paths,
        experiment_id=experiment_id,
        standing=standing,
        overall_verdict=overall_verdict,
        source_conflict=source_conflict,
        freeze_ok=freeze_ok,
        public_only=public_only,
        selected_gate=selected_gate,
        declared_caveats=declared_caveats,
        errata_addenda=errata_addenda,
        declaration=declaration,
        proof_standing=proof_standing,
        axioms_observed=axioms_observed,
        source_bound=source_bound,
        export_bound=export_bound,
        live_rechecked=live_rechecked,
        packet_sha256=packet_sha256,
        citation_sha256="",
    )
    digest = canonical_sha256(prelim.body_dict())
    return replace(prelim, citation_sha256=digest)


def _build_citation_record_from_packet(
    packet: EvidencePacket,
    *,
    target: str,
    gate: str | None = None,
) -> CitationRecord:
    if packet.kind == "empirical" and packet.empirical:
        ep = packet.empirical[0]
        selected_gate: dict[str, Any] | None = None
        if gate is not None:
            for gm in ep.gate_metrics:
                if gm.name == gate:
                    selected_gate = {
                        "name": gm.name,
                        "verdict": gm.verdict,
                        "numerator": gm.numerator,
                        "denominator": gm.denominator,
                        "exact_value": gm.exact_value,
                        "source_path": gm.source_path,
                    }
                    break
        freeze_ok: bool | None = (
            all(fr.ok for fr in ep.freeze_reports) if ep.freeze_reports else None
        )
        public_only = any(fr.public_only for fr in ep.freeze_reports)
        errata_addenda = tuple(
            sorted({
                os.path.basename(d.path)
                for d in ep.documents
                if d.kind in ("erratum", "addendum")
            })
        )
        return _seal_citation_record(
            kind="empirical",
            target=target,
            anchor_paths=packet.anchor_paths,
            experiment_id=ep.experiment_id,
            standing=ep.standing,
            overall_verdict=ep.overall_verdict,
            source_conflict=bool(packet.conflicts),
            freeze_ok=freeze_ok,
            public_only=public_only,
            selected_gate=selected_gate,
            declared_caveats=ep.declared_caveats,
            errata_addenda=errata_addenda,
            packet_sha256=packet.packet_sha256,
        )

    if packet.formal is not None:
        fp = packet.formal
        return _seal_citation_record(
            kind="formal",
            target=target,
            anchor_paths=packet.anchor_paths,
            source_conflict=bool(packet.conflicts),
            declaration=fp.declaration,
            proof_standing=fp.proof_standing,
            axioms_observed=fp.axioms_observed,
            source_bound=fp.source_bound,
            export_bound=fp.export_bound,
            live_rechecked=fp.live_rechecked,
            packet_sha256=packet.packet_sha256,
        )

    return _seal_citation_record(
        kind=packet.kind if packet.kind in ("empirical", "formal") else "empirical",
        target=target,
        anchor_paths=packet.anchor_paths,
        source_conflict=bool(packet.conflicts),
        packet_sha256=packet.packet_sha256,
    )


def generate_citation(
    target: str | Path,
    *,
    gate: str | None = None,
    repo_root: str | Path | None = None,
    declaration: str | None = None,
    receipt: dict[str, Any] | str | Path | None = None,
    phi_export: Mapping[str, Any] | None = None,
) -> CitationBundle:
    """Generate a closed deterministic Track 2A citation bundle from live evidence."""
    root = Path(repo_root).resolve() if repo_root is not None else _default_repo_root()
    target_str = str(target)
    cleaned = _clean_anchor_path(target_str)
    is_formal = bool(declaration) or cleaned.endswith(".lean") or receipt is not None or phi_export is not None

    if is_formal:
        packet = acquire_formal_packet(
            [target_str],
            declaration=declaration,
            receipt=receipt,
            phi_export=phi_export,
            repo_root=root,
        )
    else:
        packet = acquire_empirical_packet([target_str], repo_root=root)

    record = _build_citation_record_from_packet(packet, target=target_str, gate=gate)
    rendered = _render_citation_text(record)
    freeze_spec_checked: str | None = None
    drifted_files: list[dict[str, Any]] = []
    if packet.kind == "empirical" and packet.empirical:
        ep = packet.empirical[0]
        if ep.freeze_reports:
            freeze_spec_checked = ep.freeze_reports[0].spec_path
            for f_rep in ep.freeze_reports:
                for item in f_rep.mismatched:
                    drifted_files.append({
                        "spec_path": f_rep.spec_path,
                        "path": item.resolved_path or item.target,
                        "section": item.section,
                        "reason": item.reason,
                        "expected_sha256": item.expected_sha256,
                        "actual_sha256": item.actual_sha256,
                    })
                for item in f_rep.missing_required:
                    drifted_files.append({
                        "spec_path": f_rep.spec_path,
                        "path": item.resolved_path or item.target,
                        "section": item.section,
                        "reason": item.reason,
                        "expected_sha256": item.expected_sha256,
                        "actual_sha256": None,
                    })
    return CitationBundle(
        record=record,
        rendered_text=rendered,
        packet=packet,
        freeze_spec_checked=freeze_spec_checked,
        drifted_files=tuple(drifted_files),
    )


def _coerce_citation_record(raw: Any) -> tuple[CitationRecord | None, str | None]:
    if isinstance(raw, CitationBundle):
        return raw.record, None
    if isinstance(raw, CitationRecord):
        return raw, None
    if not isinstance(raw, Mapping):
        return None, f"citation_record_not_mapping:{type(raw).__name__}"
    required = ("schema", "kind", "target", "anchor_paths", "packet_sha256", "citation_sha256")
    for k in required:
        if k not in raw:
            return None, f"missing_citation_field:{k}"
    if raw.get("schema") != CITATION_SCHEMA:
        return None, "invalid_citation_schema"
    if raw.get("kind") not in ("empirical", "formal"):
        return None, "invalid_citation_kind"
    anchors_raw = raw.get("anchor_paths")
    if not isinstance(anchors_raw, Sequence) or isinstance(anchors_raw, (str, bytes)):
        return None, "invalid_citation_anchor_paths"
    selected_gate = raw.get("selected_gate")
    if selected_gate is not None and not isinstance(selected_gate, dict):
        return None, "invalid_citation_selected_gate"
    caveats_raw = raw.get("declared_caveats") or ()
    errata_raw = raw.get("errata_addenda") or ()
    axioms_raw = raw.get("axioms_observed") or ()
    try:
        rec = CitationRecord(
            schema=str(raw["schema"]),
            kind=str(raw["kind"]),
            target=str(raw["target"]),
            anchor_paths=tuple(str(a) for a in anchors_raw),
            experiment_id=raw.get("experiment_id") if isinstance(raw.get("experiment_id"), str) else None,
            standing=raw.get("standing") if isinstance(raw.get("standing"), str) else None,
            overall_verdict=raw.get("overall_verdict") if isinstance(raw.get("overall_verdict"), str) else None,
            source_conflict=raw.get("source_conflict") is True,
            freeze_ok=raw.get("freeze_ok") if isinstance(raw.get("freeze_ok"), bool) else None,
            public_only=raw.get("public_only") is True,
            selected_gate=dict(selected_gate) if isinstance(selected_gate, dict) else None,
            declared_caveats=tuple(str(c) for c in caveats_raw) if isinstance(caveats_raw, Sequence) and not isinstance(caveats_raw, (str, bytes)) else (),
            errata_addenda=tuple(str(e) for e in errata_raw) if isinstance(errata_raw, Sequence) and not isinstance(errata_raw, (str, bytes)) else (),
            declaration=raw.get("declaration") if isinstance(raw.get("declaration"), str) else None,
            proof_standing=raw.get("proof_standing") if isinstance(raw.get("proof_standing"), str) else None,
            axioms_observed=tuple(str(a) for a in axioms_raw) if isinstance(axioms_raw, Sequence) and not isinstance(axioms_raw, (str, bytes)) else (),
            source_bound=raw.get("source_bound") is True,
            export_bound=raw.get("export_bound") is True,
            live_rechecked=raw.get("live_rechecked") is True,
            packet_sha256=str(raw["packet_sha256"]),
            citation_sha256=str(raw["citation_sha256"]),
        )
    except (TypeError, ValueError) as exc:
        return None, f"citation_parse_error:{exc}"
    return rec, None


def verify_citation_text(
    claim_text: str,
    citation_record: Any,
    *,
    repo_root: str | Path | None = None,
) -> CitationVerification:
    """Verify claim_text byte/whitespace-identically against freshly acquired evidence."""
    root = Path(repo_root).resolve() if repo_root is not None else _default_repo_root()
    record, err = _coerce_citation_record(citation_record)

    def _fail(
        state: CheckState,
        reason_code: str,
        detail: str,
        *,
        evidence: EvidenceStanding = EvidenceStanding.NONE,
        expected_text: str = "",
        packet: EvidencePacket | None = None,
        witness: Any = None,
    ) -> CitationVerification:
        finding = Finding(
            check_id="citation.exact_match",
            subject_id="claim",
            state=state,
            reason_code=reason_code,
            witness=witness,
            detail=detail,
        )
        verdict = Verdict.BEI if state is CheckState.CONTRADICTED else Verdict.WEI
        return CitationVerification(
            matched=False,
            state=state,
            reason_code=reason_code,
            verdict=verdict,
            zone="HARD_FLOOR_BREACH" if verdict is Verdict.BEI else "SLIPPERY_LIGHTHOUSE",
            evidence=evidence,
            silent_clear=False,
            expected_text=expected_text,
            packet=packet,
            finding=finding,
        )

    if record is None:
        return _fail(
            CheckState.INVALID_INPUT,
            "INVALID_CITATION_RECORD",
            err or "Malformed citation record.",
        )

    recomputed_sha = canonical_sha256(record.body_dict())
    if recomputed_sha != record.citation_sha256:
        return _fail(
            CheckState.UNKNOWN,
            "CITATION_RECORD_DIGEST_MISMATCH",
            "Citation record digest does not match its canonical body.",
            witness={"expected": record.citation_sha256, "actual": recomputed_sha},
        )

    anchors = record.anchor_paths or (record.target,)
    if record.kind == "formal":
        live_packet = acquire_formal_packet(
            anchors,
            declaration=record.declaration,
            repo_root=root,
        )
    else:
        live_packet = acquire_empirical_packet(anchors, repo_root=root)

    gate_name = (
        str(record.selected_gate["name"])
        if isinstance(record.selected_gate, dict) and isinstance(record.selected_gate.get("name"), str)
        else None
    )
    live_record = _build_citation_record_from_packet(
        live_packet,
        target=record.target,
        gate=gate_name,
    )
    expected_text = _render_citation_text(live_record)

    if live_packet.conflicts:
        return _fail(
            CheckState.UNKNOWN,
            "SOURCE_CONFLICT",
            "Live evidence packet has unresolved source conflict(s).",
            evidence=EvidenceStanding.CONFLICT,
            expected_text=expected_text,
            packet=live_packet,
            witness={"conflict": True, "evidence_standing": "conflict", "conflicts": [c.to_dict() for c in live_packet.conflicts]},
        )

    if live_packet.kind == "empirical":
        if not live_packet.empirical:
            return _fail(
                CheckState.UNKNOWN,
                "MISSING_EMPIRICAL_ANCHOR",
                "No live empirical packet could be acquired for citation.",
                expected_text=expected_text,
                packet=live_packet,
            )
        ep = live_packet.empirical[0]
        if any(not fr.ok for fr in ep.freeze_reports):
            return _fail(
                CheckState.UNKNOWN,
                "FREEZE_LOCK_FAILED",
                "One or more freeze-spec checks failed on the cited experiment.",
                expected_text=expected_text,
                packet=live_packet,
                witness={"freeze_reports": [fr.counts for fr in ep.freeze_reports]},
            )
        if not (ep.status_manifest_present and ep.status_manifest_integrity_ok is True):
            return _fail(
                CheckState.UNKNOWN,
                "UNVERIFIED_STATUS_MANIFEST",
                "Cited experiment lacks a verified status.json manifest.",
                expected_text=expected_text,
                packet=live_packet,
            )
    elif live_packet.formal is not None:
        fp = live_packet.formal
        if not (fp.live_rechecked or (fp.export_bound and fp.source_bound and fp.evidence == "verified")):
            return _fail(
                CheckState.UNKNOWN,
                "UNVERIFIED_FORMAL_BACKING",
                "Formal citation lacks live independent kernel recheck or verified export backing.",
                evidence=_map_packet_evidence(fp.evidence),
                expected_text=expected_text,
                packet=live_packet,
                witness={"proof_standing": fp.proof_standing},
            )

    if live_packet.packet_sha256 != record.packet_sha256:
        return _fail(
            CheckState.UNKNOWN,
            "CITATION_STALE_PACKET",
            "Live evidence packet digest differs from the citation record's packet_sha256.",
            expected_text=expected_text,
            packet=live_packet,
            witness={"cited_packet_sha256": record.packet_sha256, "live_packet_sha256": live_packet.packet_sha256},
        )

    if _normalize_ws(claim_text) != _normalize_ws(expected_text):
        return _fail(
            CheckState.UNKNOWN,
            "CITATION_TEXT_MISMATCH",
            "Claim prose does not exactly match the deterministically rendered citation text.",
            expected_text=expected_text,
            packet=live_packet,
            witness={"expected_text": expected_text, "claim_text": claim_text},
        )

    finding = Finding(
        check_id="citation.exact_match",
        subject_id="claim",
        state=CheckState.SATISFIED,
        reason_code="CITATION_EXACT_MATCH",
        witness={
            "citation_sha256": record.citation_sha256,
            "packet_sha256": live_packet.packet_sha256,
            "public_only": live_record.public_only,
        },
        detail="Claim text matches deterministic citation rendered from verified live evidence.",
    )
    return CitationVerification(
        matched=True,
        state=CheckState.SATISFIED,
        reason_code="CITATION_EXACT_MATCH",
        verdict=Verdict.DING,
        zone="FREE_INTERIOR_SILENT",
        evidence=EvidenceStanding.VERIFIED,
        silent_clear=True,
        expected_text=expected_text,
        packet=live_packet,
        finding=finding,
    )


def _check_asserted_digests(
    asserted_digests: Sequence[dict[str, str]],
    repo_root: Path,
) -> tuple[list[Finding], list[str]]:
    findings: list[Finding] = []
    req_checks: list[str] = []
    for idx, entry in enumerate(asserted_digests):
        cid = f"digest.asserted.{idx}"
        req_checks.append(cid)
        if not isinstance(entry, Mapping):
            findings.append(Finding(
                check_id=cid,
                subject_id="asserted_digests",
                state=CheckState.INVALID_INPUT,
                reason_code="MALFORMED_ASSERTED_DIGEST",
                detail=f"asserted_digests[{idx}] must be a mapping with path and sha256",
            ))
            continue
        raw_path = entry.get("path")
        raw_sha = entry.get("sha256")
        if not isinstance(raw_path, str) or not raw_path.strip() or not isinstance(raw_sha, str) or not _EXACT_SHA256_RE.fullmatch(raw_sha.strip()):
            findings.append(Finding(
                check_id=cid,
                subject_id="asserted_digests",
                state=CheckState.INVALID_INPUT,
                reason_code="MALFORMED_ASSERTED_DIGEST",
                witness={"path": raw_path, "sha256": raw_sha},
                detail=f"asserted_digests[{idx}] requires non-empty path and 64-hex sha256",
            ))
            continue
        rel_path = _clean_anchor_path(raw_path).replace("\\", "/")
        expected_sha = raw_sha.strip().lower()
        if not _is_safe_rel_path(rel_path):
            findings.append(Finding(
                check_id=cid,
                subject_id=rel_path,
                state=CheckState.INVALID_INPUT,
                reason_code="UNSAFE_DIGEST_PATH",
                witness={"path": rel_path},
                detail="Asserted digest path escapes repository root or is absolute.",
            ))
            continue
        target = (repo_root / rel_path).resolve()
        try:
            target.relative_to(repo_root)
        except ValueError:
            findings.append(Finding(
                check_id=cid,
                subject_id=rel_path,
                state=CheckState.INVALID_INPUT,
                reason_code="UNSAFE_DIGEST_PATH",
                witness={"path": rel_path},
                detail="Resolved asserted digest path escapes repository root.",
            ))
            continue
        if not target.is_file():
            findings.append(Finding(
                check_id=cid,
                subject_id=rel_path,
                state=CheckState.UNKNOWN,
                reason_code="EXPLICIT_DIGEST_TARGET_MISSING",
                witness={"path": rel_path, "expected_sha256": expected_sha},
                detail=f"Asserted digest target file does not exist: {rel_path}",
            ))
            continue
        actual_sha = _sha256_file(target)
        if actual_sha != expected_sha:
            findings.append(Finding(
                check_id=cid,
                subject_id=rel_path,
                state=CheckState.CONTRADICTED,
                reason_code="EXPLICIT_DIGEST_MISMATCH",
                witness={
                    "path": rel_path,
                    "expected_sha256": expected_sha,
                    "actual_sha256": actual_sha,
                },
                detail=f"SHA-256 mismatch for {rel_path}.",
            ))
        else:
            findings.append(Finding(
                check_id=cid,
                subject_id=rel_path,
                state=CheckState.SATISFIED,
                reason_code="EXPLICIT_DIGEST_VERIFIED",
                witness={"path": rel_path, "sha256": actual_sha},
                detail=f"SHA-256 verified for {rel_path}.",
            ))
    return findings, req_checks


def _collect_prose_digest_notes(claim: str) -> list[dict[str, str]]:
    seen: set[str] = set()
    notes: list[dict[str, str]] = []
    for match in _PROSE_SHA256_RE.finditer(claim):
        tok = match.group(0).lower()
        if tok in seen:
            continue
        seen.add(tok)
        notes.append({
            "digest": tok,
            "reason_code": "PROSE_DIGEST_UNBOUND",
            "note": "64-hex digest in free prose is advisory only; pass asserted_digests for deterministic file verification.",
        })
    return notes


def _classify_anchors(anchor_paths: Sequence[str], repo_root: Path) -> tuple[list[str], list[str]]:
    emp_anchors: list[str] = []
    formal_anchors: list[str] = []
    for raw in anchor_paths:
        cleaned = _clean_anchor_path(raw)
        if not cleaned:
            continue
        if cleaned.endswith(".lean"):
            formal_anchors.append(raw)
            continue
        if (
            cleaned.startswith("empirical/")
            or cleaned == "empirical"
            or cleaned.endswith(("status.json", "RESULTS.md"))
            or "FREEZE-SPEC" in os.path.basename(cleaned)
        ):
            emp_anchors.append(raw)
            continue
        cand = (repo_root / cleaned).resolve()
        try:
            cand.relative_to(repo_root)
        except ValueError:
            continue
        if cand.is_dir() and (
            (cand / "status.json").is_file()
            or (cand / "RESULTS.md").is_file()
            or list(cand.glob("FREEZE-SPEC*.json"))
        ):
            emp_anchors.append(raw)
    return emp_anchors, formal_anchors


def _read_linked_doc_texts(emp_packet: EvidencePacket, repo_root: Path) -> dict[str, str]:
    texts: dict[str, str] = {}
    for ep in emp_packet.empirical:
        for doc in ep.documents:
            if doc.kind not in ("results", "erratum", "addendum"):
                continue
            cand = (repo_root / doc.path).resolve()
            try:
                cand.relative_to(repo_root)
            except ValueError:
                continue
            if cand.is_file():
                try:
                    texts[doc.path] = cand.read_text(encoding="utf-8", errors="replace")
                except OSError:
                    continue
    return texts


def _combine_packets(
    emp_packet: EvidencePacket | None,
    formal_packet: EvidencePacket | None,
) -> EvidencePacket | None:
    if emp_packet is None and formal_packet is None:
        return None
    if emp_packet is not None and formal_packet is None:
        return emp_packet
    if formal_packet is not None and emp_packet is None:
        return formal_packet
    assert_emp = emp_packet
    assert_form = formal_packet
    if assert_emp is None or assert_form is None:
        return assert_emp or assert_form

    conflicts = tuple(assert_emp.conflicts) + tuple(assert_form.conflicts)
    gaps = tuple(assert_emp.coverage_gaps) + tuple(assert_form.coverage_gaps)
    ev_set = {assert_emp.evidence, assert_form.evidence}
    if conflicts or "conflict" in ev_set:
        evidence = "conflict"
    elif ev_set == {"verified"}:
        evidence = "verified"
    elif "caller_declared" in ev_set and "unverified" not in ev_set:
        evidence = "caller_declared"
    else:
        evidence = "unverified"

    combined = EvidencePacket(
        schema=EVIDENCE_PACKET_SCHEMA,
        kind="mixed",
        anchor_paths=tuple(assert_emp.anchor_paths) + tuple(assert_form.anchor_paths),
        missing_anchors=tuple(assert_emp.missing_anchors) + tuple(assert_form.missing_anchors),
        empirical=assert_emp.empirical,
        formal=assert_form.formal,
        conflicts=conflicts,
        coverage_gaps=gaps,
        evidence=evidence,
        packet_sha256="",
    )
    sha = canonical_sha256(combined._body_dict())
    return EvidencePacket(
        schema=combined.schema,
        kind=combined.kind,
        anchor_paths=combined.anchor_paths,
        missing_anchors=combined.missing_anchors,
        empirical=combined.empirical,
        formal=combined.formal,
        conflicts=combined.conflicts,
        coverage_gaps=combined.coverage_gaps,
        evidence=combined.evidence,
        packet_sha256=sha,
    )


def evaluate_claim(
    claim: str,
    *,
    anchor_paths: Sequence[str] = (),
    repo_root: str | Path | None = None,
    asserted_digests: Sequence[dict[str, str]] | None = None,
    citation_record: dict[str, Any] | CitationRecord | CitationBundle | None = None,
    formal_declaration: str | None = None,
    formal_receipt: dict[str, Any] | str | None = None,
    independent_checker: Any = None,
    normative_alternatives: Sequence[str] = (),
    semantic_review_mode: str = "off",
    reviewer_fn: Callable[..., dict[str, Any]] | None = None,
    review_cache: SemanticReviewCache | None = None,
    allow_execution_when_satisfied: bool = False,
) -> dict[str, Any]:
    """Evaluate a claim across all applicable domains in parallel."""
    findings: list[Finding] = []
    required_checks: list[str] = []
    source_texts: dict[str, str] = {}
    try:
        root = Path(repo_root).resolve() if repo_root is not None else _default_repo_root()
    except (OSError, RuntimeError) as exc:
        # Nothing under an unresolvable root (a symlink loop, say) can be read: block, never raise.
        root = Path(repo_root) if repo_root is not None else Path(__file__).parents[2]
        required_checks.append("repo_root.resolvable")
        findings.append(Finding(
            check_id="repo_root.resolvable",
            subject_id="claim",
            state=CheckState.CONTRADICTED,
            reason_code=FORMAL_PATH_UNRESOLVABLE,
            witness={"repo_root": str(root), "error": type(exc).__name__},
            detail=f"Cannot resolve repo_root ({type(exc).__name__}: {exc}); no anchor can be read.",
        ))
        anchor_paths = ()
        asserted_digests = None
        citation_record = None

    # Advisory scan of 64-hex digests inside free prose (NEVER hard-blocks).
    prose_digest_notes = _collect_prose_digest_notes(claim)

    # 1. Explicit asserted_digests obligation (independent of status.json / routing).
    digest_checked_paths: set[str] = set()
    if asserted_digests is not None:
        digest_findings, digest_reqs = _check_asserted_digests(asserted_digests, root)
        findings.extend(digest_findings)
        required_checks.extend(digest_reqs)
        for df in digest_findings:
            if df.reason_code in (
                "EXPLICIT_DIGEST_VERIFIED",
                "EXPLICIT_DIGEST_MISMATCH",
                "EXPLICIT_DIGEST_TARGET_MISSING",
            ):
                p = df.witness.get("path") if isinstance(df.witness, Mapping) else None
                if isinstance(p, str) and p:
                    digest_checked_paths.add(_clean_anchor_path(p).replace("\\", "/"))

    # Classify anchor paths into empirical and formal sets.
    emp_anchors, formal_anchors = _classify_anchors(anchor_paths, root)
    unread = [
        str(raw)
        for raw in anchor_paths
        if raw not in emp_anchors
        and raw not in formal_anchors
        and _clean_anchor_path(raw).replace("\\", "/") not in digest_checked_paths
    ]
    if unread:  # say so, or a named source would seem to have been read
        required_checks.append("anchors.recognised")
        findings.append(Finding(
            check_id="anchors.recognised",
            subject_id="claim",
            state=CheckState.UNKNOWN,
            reason_code="ANCHOR_NOT_RECOGNISED",
            witness={"anchors": unread},
            detail="These paths are neither empirical results nor Lean files, so they were not read.",
        ))
    coerced_citation: CitationRecord | None = None
    if citation_record is not None:
        coerced_citation, _ = _coerce_citation_record(citation_record)
        if coerced_citation is not None:
            if coerced_citation.kind == "empirical" and not emp_anchors:
                emp_anchors = list(coerced_citation.anchor_paths or (coerced_citation.target,))
            elif coerced_citation.kind == "formal" and not formal_anchors:
                formal_anchors = list(coerced_citation.anchor_paths or (coerced_citation.target,))

    # 2. Empirical domain obligation.
    emp_packet: EvidencePacket | None = None
    if emp_anchors:
        emp_packet = acquire_empirical_packet(emp_anchors, repo_root=root)
        source_texts.update(_read_linked_doc_texts(emp_packet, root))
        if emp_packet.missing_anchors:
            required_checks.append("empirical.anchors")
            findings.append(Finding(
                check_id="empirical.anchors",
                subject_id="empirical",
                state=CheckState.UNKNOWN,
                reason_code="MISSING_EMPIRICAL_ANCHOR",
                witness={"missing_anchors": list(emp_packet.missing_anchors)},
                detail="One or more empirical anchor paths could not be resolved.",
            ))
        for c_idx, conflict in enumerate(emp_packet.conflicts):
            cid = f"empirical.conflict.{c_idx}"
            required_checks.append(cid)
            findings.append(Finding(
                check_id=cid,
                subject_id=conflict.left_source or "empirical",
                state=CheckState.UNKNOWN,
                reason_code="SOURCE_CONFLICT",
                witness={
                    **conflict.to_dict(),
                    "conflict": True,
                    "evidence_standing": "conflict",
                },
                detail=conflict.detail,
            ))
        for e_idx, ep in enumerate(emp_packet.empirical):
            subj = ep.experiment_id or ep.anchor_dir
            if not ep.status_manifest_present:
                cid = f"empirical.{e_idx}.status_manifest"
                required_checks.append(cid)
                findings.append(Finding(
                    check_id=cid,
                    subject_id=subj,
                    state=CheckState.UNKNOWN,
                    reason_code="MISSING_STATUS_MANIFEST",
                    witness={
                        "anchor_dir": ep.anchor_dir,
                        "results_acquired": any(d.kind == "results" for d in ep.documents),
                    },
                    detail="status.json manifest missing; RESULTS.md and adjacent docs still attached to packet.",
                ))
            elif ep.status_manifest_integrity_ok is not True:
                cid = f"empirical.{e_idx}.status_manifest"
                required_checks.append(cid)
                findings.append(Finding(
                    check_id=cid,
                    subject_id=subj,
                    state=CheckState.UNKNOWN,
                    reason_code="INVALID_STATUS_MANIFEST",
                    witness={"anchor_dir": ep.anchor_dir, "coverage_gaps": list(ep.coverage_gaps)},
                    detail="status.json manifest failed integrity or self-digest validation.",
                ))
            else:
                cid = f"empirical.{e_idx}.status_manifest"
                required_checks.append(cid)
                withheld_names = sorted({
                    ent.target
                    for fr in ep.freeze_reports
                    for ent in fr.withheld_declared
                })
                findings.append(Finding(
                    check_id=cid,
                    subject_id=subj,
                    state=CheckState.SATISFIED,
                    reason_code="EMPIRICAL_PACKET_ACQUIRED",
                    witness={
                        "experiment_id": ep.experiment_id,
                        "standing": ep.standing,
                        "overall_verdict": ep.overall_verdict,
                        "quarantined": ep.quarantined,
                        "external_private_files": list(ep.external_private_files),
                        "withheld_declared": withheld_names,
                    },
                    detail=f"Acquired empirical manifest ({ep.overall_verdict or 'UNKNOWN'}).",
                ))
            for f_idx, fr in enumerate(ep.freeze_reports):
                cid = f"empirical.{e_idx}.freeze.{f_idx}"
                required_checks.append(cid)
                if fr.mismatched:
                    findings.append(Finding(
                        check_id=cid,
                        subject_id=subj,
                        state=CheckState.CONTRADICTED,
                        reason_code="FREEZE_LOCK_MISMATCH",
                        witness={
                            "spec_path": fr.spec_path,
                            "mismatched": [m.to_dict() for m in fr.mismatched],
                        },
                        detail=f"Freeze-spec hash mismatch in {fr.spec_path}.",
                    ))
                elif not fr.ok:
                    findings.append(Finding(
                        check_id=cid,
                        subject_id=subj,
                        state=CheckState.UNKNOWN,
                        reason_code="FREEZE_LOCK_INCOMPLETE",
                        witness={"spec_path": fr.spec_path, "counts": fr.counts},
                        detail=f"Freeze-spec verification incomplete in {fr.spec_path}.",
                    ))
                else:
                    findings.append(Finding(
                        check_id=cid,
                        subject_id=subj,
                        state=CheckState.SATISFIED,
                        reason_code="FREEZE_LOCK_VERIFIED",
                        witness={
                            "spec_path": fr.spec_path,
                            "public_only": fr.public_only,
                            "withheld_declared": [w.target for w in fr.withheld_declared],
                            "total_verified": fr.total_verified,
                        },
                        detail=f"Freeze-spec verified ({fr.total_verified} locked file(s)).",
                    ))

    # 3. Formal domain obligation.
    formal_packet: EvidencePacket | None = None
    has_formal_obligation = bool(
        formal_anchors
        or formal_declaration is not None
        or formal_receipt is not None
        or independent_checker is not None
    )
    if has_formal_obligation:
        receipt_arg: Any = formal_receipt if formal_receipt is not None else independent_checker
        formal_decl = formal_declaration or (
            coerced_citation.declaration if coerced_citation is not None else None
        )
        formal_packet = acquire_formal_packet(
            formal_anchors,
            declaration=formal_decl,
            receipt=receipt_arg,
            repo_root=root,
        )
        fp = formal_packet.formal
        if formal_packet.conflicts:
            for c_idx, conflict in enumerate(formal_packet.conflicts):
                cid = f"formal.conflict.{c_idx}"
                required_checks.append(cid)
                conflict_state = (
                    CheckState.CONTRADICTED
                    if conflict.code in NANODA_V3_CONTRADICTED_REASON_CODES
                    or conflict.code == FORMAL_PATH_UNRESOLVABLE
                    else CheckState.UNKNOWN
                )
                findings.append(Finding(
                    check_id=cid,
                    subject_id=formal_decl or "formal",
                    state=conflict_state,
                    reason_code=conflict.code,
                    witness={
                        **conflict.to_dict(),
                        "conflict": True,
                        "evidence_standing": "conflict",
                    },
                    detail=conflict.detail,
                ))
        elif fp is not None:
            cid = "formal.verification"
            required_checks.append(cid)
            if fp.error_code == "BARE_CHECKER_NAME_WITHOUT_RECEIPT":
                findings.append(Finding(
                    check_id=cid,
                    subject_id=fp.declaration or "formal",
                    state=CheckState.UNKNOWN,
                    reason_code="BARE_CHECKER_NAME_UNVERIFIED",
                    witness={
                        "checker_label": fp.checker_label,
                        "proof_standing": fp.proof_standing,
                        "evidence_standing": "none",
                    },
                    detail=fp.note,
                ))
            elif fp.error_code in NANODA_V3_CONTRADICTED_REASON_CODES:
                findings.append(Finding(
                    check_id=cid,
                    subject_id=fp.declaration or "formal",
                    state=CheckState.CONTRADICTED,
                    reason_code=fp.error_code,
                    witness={
                        "proof_standing": fp.proof_standing,
                        "error_code": fp.error_code,
                        "axioms_observed": list(fp.axioms_observed),
                    },
                    detail=fp.note or f"Formal receipt rejected: {fp.error_code}.",
                ))
            elif fp.proof_standing == "DIGEST_CONSISTENT":
                findings.append(Finding(
                    check_id=cid,
                    subject_id=fp.declaration or "formal",
                    state=CheckState.UNKNOWN,
                    reason_code="UNSIGNED_CALLER_RECEIPT_UNRECHECKED",
                    witness={
                        "checker_label": fp.checker_label,
                        "proof_standing": fp.proof_standing,
                        "evidence_standing": "caller_declared",
                        "live_rechecked": False,
                    },
                    detail="Unsigned caller-supplied receipt is capped at DIGEST_CONSISTENT and never GROUNDED.",
                ))
            elif fp.live_rechecked:
                findings.append(Finding(
                    check_id=cid,
                    subject_id=fp.declaration or "formal",
                    state=CheckState.SATISFIED,
                    reason_code="FORMAL_LIVE_RECHECKED",
                    witness={
                        "checker_label": fp.checker_label,
                        "proof_standing": fp.proof_standing,
                        "axioms_observed": list(fp.axioms_observed),
                    },
                    detail="Formal proof live-rechecked by independent kernel.",
                ))
            else:
                raw_code = (fp.error_code or "").strip()
                findings.append(Finding(
                    check_id=cid,
                    subject_id=fp.declaration or "formal",
                    state=CheckState.UNKNOWN,
                    reason_code=raw_code if raw_code else "FORMAL_PROOF_UNVERIFIED",
                    witness={
                        "proof_standing": fp.proof_standing,
                        "error_code": fp.error_code,
                    },
                    detail=fp.note or "Formal verification incomplete.",
                ))

    combined_packet = _combine_packets(emp_packet, formal_packet)

    # 4. Track 2A exact deterministic citation fast-path.
    citation_matched = False
    if citation_record is not None:
        cit_ver = verify_citation_text(claim, citation_record, repo_root=root)
        required_checks.append("citation.exact_match")
        findings.append(cit_ver.finding)
        citation_matched = cit_ver.matched
        if combined_packet is None and cit_ver.packet is not None:
            combined_packet = cit_ver.packet

    # 5. Track 2B semantic review (runs whenever NOT exact-matched by Track 2A).
    semantic_receipt_out: dict[str, Any] | None = None
    ai_reviewed_standing = False
    if not citation_matched:
        if semantic_review_mode not in ("off", "cached", "live"):
            required_checks.append("semantic.review")
            findings.append(Finding(
                check_id="semantic.review",
                subject_id="claim",
                state=CheckState.INVALID_INPUT,
                reason_code="INVALID_SEMANTIC_REVIEW_MODE",
                witness={"semantic_review_mode": semantic_review_mode},
                detail="semantic_review_mode must be 'off', 'cached', or 'live'.",
            ))
        elif combined_packet is None:
            if bool(asserted_digests) and not claim.strip():
                pass  # Pure structured digest verification (zero free prose to review).
            else:
                required_checks.append("semantic.review")
                findings.append(Finding(
                    check_id="semantic.review",
                    subject_id="claim",
                    state=CheckState.UNKNOWN,
                    reason_code="NO_EVIDENCE_ANCHOR" if not asserted_digests else "PROSE_NOT_SEMANTICALLY_REVIEWED",
                    detail=(
                        "No empirical or formal evidence anchor provided."
                        if not asserted_digests
                        else "Prose claim was not semantically reviewed against an evidence packet."
                    ),
                ))
        elif semantic_review_mode == "off":
            required_checks.append("semantic.review")
            findings.append(Finding(
                check_id="semantic.review",
                subject_id="claim",
                state=CheckState.UNKNOWN,
                reason_code="PROSE_NOT_SEMANTICALLY_REVIEWED",
                detail="Semantic review is off; free prose cannot clear deterministically.",
            ))
        else:
            required_checks.append("semantic.review")
            review_input = build_review_input(
                claim,
                combined_packet,
                source_texts=source_texts or None,
            )
            if not review_input.in_budget:
                findings.append(Finding(
                    check_id="semantic.review",
                    subject_id="claim",
                    state=CheckState.UNKNOWN,
                    reason_code="INCOMPLETE_COVERAGE",
                    witness={
                        "char_count": review_input.char_count,
                        "max_chars": review_input.max_chars,
                        "coverage_status": review_input.coverage_status,
                    },
                    detail="Review input exceeded context budget; refusing silent truncation.",
                ))
            else:
                raw_receipt: dict[str, Any] | None = None
                cache_key: str | None = None
                if reviewer_fn is not None:
                    hint_mid = str(getattr(reviewer_fn, "model_id", "") or "").strip()
                    hint_rver = str(getattr(reviewer_fn, "runner_version", "") or "").strip()
                    cached_hit: dict[str, Any] | None = None
                    if review_cache is not None and hint_mid and hint_rver:
                        cache_key = review_cache.key_for(
                            claim_sha256=review_input.claim_sha256,
                            packet_sha256=review_input.packet_sha256,
                            rubric_sha256=review_input.rubric_sha256,
                            model_id=hint_mid,
                            runner_version=hint_rver,
                        )
                        cached_hit = review_cache.get(cache_key)
                    if cached_hit is not None:
                        raw_receipt = cached_hit
                    else:
                        probe_receipt = reviewer_fn(review_input)
                        if isinstance(probe_receipt, dict):
                            mid = str(probe_receipt.get("model_id", "")).strip()
                            rver = str(probe_receipt.get("runner_version", "")).strip()
                            if review_cache is not None and mid and rver:
                                cache_key = review_cache.key_for(
                                    claim_sha256=review_input.claim_sha256,
                                    packet_sha256=review_input.packet_sha256,
                                    rubric_sha256=review_input.rubric_sha256,
                                    model_id=mid,
                                    runner_version=rver,
                                )
                                cached = review_cache.get(cache_key)
                                if cached is not None:
                                    raw_receipt = cached
                                else:
                                    raw_receipt = probe_receipt
                                    if probe_receipt.get("review_outcome") in (
                                        "DISCREPANCY_FOUND",
                                        "NONE_FOUND",
                                        "AMBIGUOUS",
                                        "INSUFFICIENT_EVIDENCE",
                                    ):
                                        review_cache.put(cache_key, probe_receipt)
                            else:
                                raw_receipt = probe_receipt
                        else:
                            raw_receipt = probe_receipt  # type: ignore[assignment]
                elif semantic_review_mode == "live":
                    default_key: str | None = None
                    cached_live: dict[str, Any] | None = None
                    if review_cache is not None:
                        default_key = review_cache.key_for(
                            claim_sha256=review_input.claim_sha256,
                            packet_sha256=review_input.packet_sha256,
                            rubric_sha256=review_input.rubric_sha256,
                            model_id="claude-default",
                            runner_version="local-cli-v1",
                        )
                        cached_live = review_cache.get(default_key)
                    if cached_live is not None:
                        raw_receipt = cached_live
                    else:
                        raw_receipt = run_local_cli_reviewer(review_input)
                        if review_cache is not None and isinstance(raw_receipt, dict):
                            mid = str(raw_receipt.get("model_id", "")).strip()
                            rver = str(raw_receipt.get("runner_version", "")).strip()
                            if mid and rver:
                                cache_key = review_cache.key_for(
                                    claim_sha256=review_input.claim_sha256,
                                    packet_sha256=review_input.packet_sha256,
                                    rubric_sha256=review_input.rubric_sha256,
                                    model_id=mid,
                                    runner_version=rver,
                                )
                                review_cache.put(cache_key, raw_receipt)
                else:
                    # "cached" mode without reviewer_fn: lookup requires no live call.
                    findings.append(Finding(
                        check_id="semantic.review",
                        subject_id="claim",
                        state=CheckState.UNKNOWN,
                        reason_code="SEMANTIC_REVIEW_CACHE_MISS",
                        detail="No cached semantic receipt available and reviewer_fn not supplied.",
                    ))

                if raw_receipt is not None:
                    validated = validate_semantic_receipt(
                        raw_receipt,
                        claim,
                        combined_packet,
                        expected_rubric_sha256=review_input.rubric_sha256,
                        source_texts=source_texts or None,
                        in_budget=review_input.in_budget,
                    )
                    semantic_receipt_out = validated.to_dict()
                    if validated.valid and validated.receipt_origin == "trusted_local_runner":
                        ai_reviewed_standing = True
                    findings.extend(receipt_to_findings(validated, subject_id="claim", check_id="semantic.review"))

    # Determine default evidence standing honestly.
    if combined_packet is not None:
        base_ev = _map_packet_evidence(combined_packet.evidence)
    elif asserted_digests is not None and any(f.state is CheckState.SATISFIED for f in findings):
        base_ev = EvidenceStanding.VERIFIED
    else:
        base_ev = EvidenceStanding.NONE

    if citation_matched and base_ev is EvidenceStanding.VERIFIED:
        default_evidence = EvidenceStanding.VERIFIED
    elif base_ev is EvidenceStanding.CONFLICT:
        default_evidence = EvidenceStanding.CONFLICT
    elif ai_reviewed_standing:
        default_evidence = EvidenceStanding.AI_REVIEWED
    else:
        default_evidence = base_ev

    decision = reduce_findings(
        findings,
        required_checks,
        normative_alternatives=normative_alternatives,
        default_evidence=default_evidence,
        allow_execution_when_satisfied=allow_execution_when_satisfied,
        scope_note="open-mirror multi-domain claim check (Track 2A/2B)",
    )
    dec_dict = decision.to_dict()
    return {
        "decision": dec_dict,
        "verdict": dec_dict["verdict"],
        "zone": dec_dict["zone"],
        "overall_status": dec_dict["overall_status"],
        "interrupt": dec_dict["interrupt"],
        "evidence": dec_dict["evidence"],
        "execution_permitted": dec_dict["execution_permitted"],
        "blocks_action": dec_dict["blocks_action"],
        "silent_clear": dec_dict["silent_clear"],
        "findings": dec_dict["findings"],
        "required_checks": dec_dict["required_checks"],
        "open_walls": dec_dict["open_walls"],
        "sacrificed_alternatives": dec_dict["sacrificed_alternatives"],
        "reasons": dec_dict["reasons"],
        "probes": dec_dict["probes"],
        "exit_code": dec_dict["exit_code"],
        "packet_sha256": combined_packet.packet_sha256 if combined_packet is not None else None,
        "semantic_receipt": semantic_receipt_out,
        "prose_digest_notes": prose_digest_notes,
        "overall_certification": dec_dict["overall_certification"],
        "normative_stance": dec_dict["normative_stance"],
        "no_default_winner": dec_dict["no_default_winner"],
        "required_wall": dec_dict["required_wall"],
    }


__all__ = [
    "CITATION_SCHEMA",
    "CitationBundle",
    "CitationRecord",
    "CitationVerification",
    "evaluate_claim",
    "generate_citation",
    "verify_citation_text",
]
