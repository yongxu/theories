"""Typed read-only evidence acquisition (`EvidencePacket`, NOT `GroundTruthPacket`).

An internally consistent `status.json` can still contradict `RESULTS.md`, omit an
erratum, or misstate reality. This module acquires raw anchored evidence faithfully,
surfaces conflicts explicitly, and never invokes free-prose audit classifiers.

Pure Python 3.11+ standard library only. Safe under `python3 -B -O`:
- ZERO bare `assert` statements
- ZERO floating-point math or literals
- Canonical SHA-256 `packet_sha256` over deterministic JSON payload
- Calls ONLY low-level helpers from `mirror.second_checker` (never
  `audit_ai_claim`, `audit_claim_with_typed_receipt`, or `audit_claim_unified`).
"""

from __future__ import annotations

from dataclasses import asdict, dataclass, replace
import hashlib
import json
from pathlib import Path
import re
from typing import Any, Mapping, Sequence

from mirror.verifiers.freeze_locks import FreezeLockReport, sha256_file, verify_freeze_spec
from mirror.verifiers.lean_obligations import validate_phi_export_decl
from mirror.verifiers.receipt_adapters import (
    NANODA_V3_BUNDLE_SCHEMA,
    NANODA_V3_CONTRADICTED_REASON_CODES,
    NANODA_V3_MODULE_SCHEMA,
    validate_nanoda_v3_receipt,
)
from mirror.verifiers.second_checker import (
    SECOND_CHECKER_RECEIPT_SCHEMA,
    extract_lean_declaration_statement_sha256,
    is_independent_lean_checker,
    is_non_independent_checker,
    verify_second_checker_receipt,
)

EVIDENCE_PACKET_SCHEMA = "open-mirror-evidence-packet/v1"
# Conflict code for a formal anchor or repo root that cannot be resolved (e.g. a symlink loop):
# the named source cannot be read, so the claim resting on it is blocked, not left open.
FORMAL_PATH_UNRESOLVABLE = "FORMAL_PATH_UNRESOLVABLE"

PROOF_STANDINGS: tuple[str, ...] = (
    "SUPPLIED_UNVERIFIED",
    "DIGEST_CONSISTENT",
    "SOURCE_BOUND",
    "EXPORT_BOUND",
    "LIVE_INDEPENDENTLY_RECHECKED",
    "TRUSTED_PREVIOUS_RECHECK",
)

_SHA256_HEX_RE = re.compile(r"^[0-9a-fA-F]{64}$")
_OVERALL_STATUS_LINE_RE = re.compile(
    r"(?im)^\s*(?:>\s*)?(?:\*\*)?(?:overall\s+(?:status|verdict)|primary\s+verdict|final\s+verdict)(?:\*\*)?\s*[:：]\s*[`*\s]*([A-Z][A-Z0-9_-]{1,31})[`*\s]*(?:\||$|\n|\(|—|--)",
)
_KNOWN_VERDICTS: frozenset[str] = frozenset({
    "PASS",
    "PASSED",
    "FAIL",
    "FAILED",
    "DEFEATED",
    "KILLED",
    "WITHDRAW",
    "WITHDRAWN",
    "MIXED",
    "INCONCLUSIVE",
    "PARTIAL",
    "WEI",
    "QUARANTINED",
    "ATTENTION",
})
_VERDICT_CANON: dict[str, str] = {
    "PASSED": "PASS",
    "FAILED": "FAIL",
    "WITHDRAWN": "WITHDRAW",
}


def _reject_float_constant(raw: str) -> Any:
    raise ValueError(f"non-finite JSON constant forbidden: {raw!r}")


def _canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode(
        "utf-8"
    )


def _sha256_json(obj: Any) -> str:
    return hashlib.sha256(_canonical_json_bytes(obj)).hexdigest()


def _canon_verdict(val: str | None) -> str | None:
    if not isinstance(val, str):
        return None
    up = val.strip().upper()
    if not up:
        return None
    return _VERDICT_CANON.get(up, up)


def _compute_status_manifest_sha256(manifest: Mapping[str, Any]) -> str:
    body = {k: v for k, v in manifest.items() if k != "manifest_sha256"}
    return _sha256_json(body)


def _clean_anchor_path(raw: str) -> str:
    cleaned = str(raw).strip()
    if cleaned.startswith("HEAD:"):
        cleaned = cleaned[len("HEAD:"):]
    if "#" in cleaned:
        cleaned = cleaned.split("#", 1)[0]
    return cleaned.strip()


def _safe_rel_to_root(path: Path, root: Path) -> str | None:
    try:
        return path.resolve().relative_to(root).as_posix()
    except (OSError, ValueError):
        return None


def _read_json_no_floats(path: Path) -> tuple[Any | None, str | None]:
    try:
        text = path.read_text(encoding="utf-8")
    except OSError as exc:
        return None, f"unreadable:{type(exc).__name__}"
    try:
        return (
            json.loads(text, parse_float=str, parse_constant=_reject_float_constant),
            None,
        )
    except (json.JSONDecodeError, ValueError) as exc:
        return None, f"invalid_json:{type(exc).__name__}"


@dataclass(frozen=True)
class LinkedDocument:
    """Content-bound supporting document (`RESULTS.md`, `ERRATUM*.md`, `ADDENDUM*.md`)."""

    kind: str  # "results" | "erratum" | "addendum" | "status_manifest"
    path: str
    sha256: str
    headline_verdict: str | None = None

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass(frozen=True)
class GateMetric:
    """Structured gate or exact ratio metric extracted from a report JSON."""

    source_path: str
    name: str
    verdict: str | None = None
    numerator: int | None = None
    denominator: int | None = None
    exact_value: str | None = None

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass(frozen=True)
class SourceConflict:
    """Explicit contradiction detected across evidence sources for the same anchor."""

    code: str
    left_source: str
    left_value: str
    right_source: str
    right_value: str
    detail: str
    evidence: str = "conflict"

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass(frozen=True)
class EmpiricalPacket:
    """Acquired empirical evidence bundle for one experiment directory."""

    anchor_dir: str
    experiment_id: str | None
    status_manifest_present: bool
    status_manifest_path: str | None
    status_manifest_sha256: str | None
    status_manifest_integrity_ok: bool | None
    standing: str | None
    overall_verdict: str | None
    results_headline_verdict: str | None
    quarantined: bool
    declared_caveats: tuple[str, ...]
    external_private_files: tuple[str, ...]
    documents: tuple[LinkedDocument, ...]
    freeze_reports: tuple[FreezeLockReport, ...]
    gate_metrics: tuple[GateMetric, ...]
    conflicts: tuple[SourceConflict, ...]
    coverage_gaps: tuple[str, ...]

    def to_dict(self) -> dict[str, Any]:
        return {
            "anchor_dir": self.anchor_dir,
            "experiment_id": self.experiment_id,
            "status_manifest_present": self.status_manifest_present,
            "status_manifest_path": self.status_manifest_path,
            "status_manifest_sha256": self.status_manifest_sha256,
            "status_manifest_integrity_ok": self.status_manifest_integrity_ok,
            "standing": self.standing,
            "overall_verdict": self.overall_verdict,
            "results_headline_verdict": self.results_headline_verdict,
            "quarantined": self.quarantined,
            "declared_caveats": list(self.declared_caveats),
            "external_private_files": list(self.external_private_files),
            "documents": [d.to_dict() for d in self.documents],
            "freeze_reports": [fr.to_dict() for fr in self.freeze_reports],
            "gate_metrics": [gm.to_dict() for gm in self.gate_metrics],
            "conflicts": [c.to_dict() for c in self.conflicts],
            "coverage_gaps": list(self.coverage_gaps),
        }


@dataclass(frozen=True)
class FormalPacket:
    """Acquired formal verification evidence for a Lean declaration/receipt/export."""

    declaration: str | None
    anchor_paths: tuple[str, ...]
    checker_label: str | None
    proof_standing: str
    evidence: str  # "unverified" | "caller_declared" | "verified" | "conflict"
    receipt_schema: str | None
    receipt_digest_valid: bool | None
    source_bound: bool
    export_bound: bool
    live_rechecked: bool
    header_sha256: str | None
    axioms_observed: tuple[str, ...]
    binders: tuple[dict[str, Any], ...]
    conclusion_pretty: str | None
    phi_export_valid: bool | None
    phi_export_errors: tuple[str, ...]
    error_code: str | None
    note: str
    coverage_gaps: tuple[str, ...]

    def to_dict(self) -> dict[str, Any]:
        return {
            "declaration": self.declaration,
            "anchor_paths": list(self.anchor_paths),
            "checker_label": self.checker_label,
            "proof_standing": self.proof_standing,
            "evidence": self.evidence,
            "receipt_schema": self.receipt_schema,
            "receipt_digest_valid": self.receipt_digest_valid,
            "source_bound": self.source_bound,
            "export_bound": self.export_bound,
            "live_rechecked": self.live_rechecked,
            "header_sha256": self.header_sha256,
            "axioms_observed": list(self.axioms_observed),
            "binders": list(self.binders),
            "conclusion_pretty": self.conclusion_pretty,
            "phi_export_valid": self.phi_export_valid,
            "phi_export_errors": list(self.phi_export_errors),
            "error_code": self.error_code,
            "note": self.note,
            "coverage_gaps": list(self.coverage_gaps),
        }


@dataclass(frozen=True)
class EvidencePacket:
    """Top-level canonical evidence packet (empirical, formal, or both)."""

    schema: str
    kind: str  # "empirical" | "formal"
    anchor_paths: tuple[str, ...]
    missing_anchors: tuple[str, ...]
    empirical: tuple[EmpiricalPacket, ...]
    formal: FormalPacket | None
    conflicts: tuple[SourceConflict, ...]
    coverage_gaps: tuple[str, ...]
    evidence: str  # "verified" | "caller_declared" | "unverified" | "conflict"
    packet_sha256: str

    def _body_dict(self) -> dict[str, Any]:
        return {
            "schema": self.schema,
            "kind": self.kind,
            "anchor_paths": list(self.anchor_paths),
            "missing_anchors": list(self.missing_anchors),
            "empirical": [ep.to_dict() for ep in self.empirical],
            "formal": self.formal.to_dict() if self.formal is not None else None,
            "conflicts": [c.to_dict() for c in self.conflicts],
            "coverage_gaps": list(self.coverage_gaps),
            "evidence": self.evidence,
        }

    def to_dict(self) -> dict[str, Any]:
        out = self._body_dict()
        out["packet_sha256"] = self.packet_sha256
        return out


def _seal_packet(prelim: EvidencePacket) -> EvidencePacket:
    return replace(prelim, packet_sha256=_sha256_json(prelim._body_dict()))


def _extract_results_headline_verdict(text: str) -> str | None:
    head = text[:4000]
    for match in _OVERALL_STATUS_LINE_RE.finditer(head):
        token = _canon_verdict(match.group(1))
        if token in _KNOWN_VERDICTS:
            return token
    return None


def _climb_to_experiment_dir(start: Path, repo_root: Path) -> Path:
    """Climb parent directories (bounded by `empirical/` and `repo_root`) to find suite root."""
    cur = start if start.is_dir() else start.parent
    cur = cur.resolve()
    emp_root = (repo_root / "empirical").resolve()
    best_with_spec_or_results: Path | None = None

    while True:
        if (cur / "status.json").is_file():
            return cur
        if best_with_spec_or_results is None and (
            (cur / "RESULTS.md").is_file() or list(cur.glob("FREEZE-SPEC*.json"))
        ):
            best_with_spec_or_results = cur
        if cur == emp_root or cur == repo_root or cur.parent == cur:
            break
        # Do not climb past `empirical/` into repo root when anchor lives under `empirical/`.
        if cur.parent == emp_root:
            break
        cur = cur.parent

    if best_with_spec_or_results is not None:
        return best_with_spec_or_results
    return (start if start.is_dir() else start.parent).resolve()


def _is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _extract_gate_metrics_from_report(report_rel: str, data: Mapping[str, Any]) -> list[GateMetric]:
    metrics: list[GateMetric] = []
    gates = data.get("gates")
    if isinstance(gates, dict):
        for gname, gval in sorted(gates.items()):
            if isinstance(gval, bool):
                metrics.append(GateMetric(
                    source_path=report_rel,
                    name=str(gname),
                    verdict="PASS" if gval else "FAIL",
                ))
            elif isinstance(gval, dict):
                verdict = gval.get("verdict")
                if not isinstance(verdict, str):
                    passed = gval.get("passed")
                    verdict = ("PASS" if passed else "FAIL") if isinstance(passed, bool) else None
                num = gval.get("numerator")
                den = gval.get("denominator")
                if not _is_strict_int(num):
                    for nk in ("tp", "hits", "count", "passed_count", "correct"):
                        if _is_strict_int(gval.get(nk)):
                            num = gval[nk]
                            break
                if not _is_strict_int(den):
                    for dk in ("total", "n", "denominator_n", "of"):
                        if _is_strict_int(gval.get(dk)):
                            den = gval[dk]
                            break
                exact = None
                for ek in ("value", "exact", "ratio", "rate"):
                    if isinstance(gval.get(ek), str) and gval[ek].strip():
                        exact = gval[ek].strip()
                        break
                metrics.append(GateMetric(
                    source_path=report_rel,
                    name=str(gname),
                    verdict=str(verdict).upper() if isinstance(verdict, str) else None,
                    numerator=num if _is_strict_int(num) else None,
                    denominator=den if _is_strict_int(den) else None,
                    exact_value=exact,
                ))
            elif isinstance(gval, str):
                metrics.append(GateMetric(
                    source_path=report_rel,
                    name=str(gname),
                    exact_value=gval.strip(),
                ))

    # Extract top-level exact ratio fields if present (e.g. snow crab report).
    for key in sorted(data.keys()):
        if key.endswith("_exact") and isinstance(data[key], str) and data[key].strip():
            metrics.append(GateMetric(
                source_path=report_rel,
                name=key,
                exact_value=data[key].strip(),
            ))

    return metrics


def _collect_empirical_dir(exp_dir: Path, repo_root: Path) -> EmpiricalPacket:
    dir_rel = _safe_rel_to_root(exp_dir, repo_root) or str(exp_dir)
    documents: list[LinkedDocument] = []
    conflicts: list[SourceConflict] = []
    coverage_gaps: list[str] = []

    status_path = exp_dir / "status.json"
    status_present = status_path.is_file()
    status_rel: str | None = None
    status_sha: str | None = None
    status_integrity_ok: bool | None = None
    experiment_id: str | None = None
    standing: str | None = None
    overall_verdict: str | None = None
    quarantined = False
    declared_caveats: tuple[str, ...] = ()
    external_private_files: tuple[str, ...] = ()
    manifest_results_sha: str | None = None

    if status_present:
        status_rel = _safe_rel_to_root(status_path, repo_root) or str(status_path)
        status_sha = sha256_file(status_path)
        documents.append(LinkedDocument(
            kind="status_manifest",
            path=status_rel,
            sha256=status_sha,
        ))
        parsed, parse_err = _read_json_no_floats(status_path)
        if not isinstance(parsed, dict):
            status_integrity_ok = False
            coverage_gaps.append(f"INVALID_STATUS_MANIFEST:{parse_err or 'not_dict'}")
        else:
            exp_id_raw = parsed.get("experiment_id")
            if isinstance(exp_id_raw, str) and exp_id_raw.strip():
                experiment_id = exp_id_raw.strip()
            standing_raw = parsed.get("standing")
            if isinstance(standing_raw, str) and standing_raw.strip():
                standing = standing_raw.strip()
            verdict_raw = parsed.get("overall_verdict")
            if isinstance(verdict_raw, str) and verdict_raw.strip():
                overall_verdict = _canon_verdict(verdict_raw)
            quarantined = parsed.get("quarantined") is True
            raw_caveats = parsed.get("declared_caveats")
            if isinstance(raw_caveats, list):
                declared_caveats = tuple(str(c) for c in raw_caveats if isinstance(c, str))
            raw_priv = parsed.get("external_private_files")
            if isinstance(raw_priv, list):
                external_private_files = tuple(
                    str(p).strip() for p in raw_priv if isinstance(p, str) and str(p).strip()
                )
            declared_msha = parsed.get("manifest_sha256")
            if isinstance(declared_msha, str) and _SHA256_HEX_RE.fullmatch(declared_msha.strip()):
                computed = _compute_status_manifest_sha256(parsed)
                status_integrity_ok = (computed == declared_msha.strip().lower())
                if not status_integrity_ok:
                    conflicts.append(SourceConflict(
                        code="STATUS_MANIFEST_DIGEST_MISMATCH",
                        left_source=status_rel,
                        left_value=declared_msha.strip().lower(),
                        right_source=status_rel,
                        right_value=computed,
                        detail="status.json manifest_sha256 does not match canonical body digest.",
                    ))
            else:
                status_integrity_ok = False
                coverage_gaps.append("STATUS_MANIFEST_MISSING_SELF_DIGEST")
            raw_rsha = parsed.get("results_sha256")
            if isinstance(raw_rsha, str) and _SHA256_HEX_RE.fullmatch(raw_rsha.strip()):
                manifest_results_sha = raw_rsha.strip().lower()
    else:
        coverage_gaps.append("MISSING_STATUS_MANIFEST")

    # Collect RESULTS.md (always, even if status.json is missing).
    results_headline: str | None = None
    results_path = exp_dir / "RESULTS.md"
    if results_path.is_file():
        res_rel = _safe_rel_to_root(results_path, repo_root) or str(results_path)
        res_sha = sha256_file(results_path)
        res_text = results_path.read_text(encoding="utf-8", errors="replace")
        results_headline = _extract_results_headline_verdict(res_text)
        documents.append(LinkedDocument(
            kind="results",
            path=res_rel,
            sha256=res_sha,
            headline_verdict=results_headline,
        ))
        if manifest_results_sha is not None and res_sha != manifest_results_sha:
            conflicts.append(SourceConflict(
                code="RESULTS_SHA256_MISMATCH",
                left_source=status_rel or dir_rel,
                left_value=manifest_results_sha,
                right_source=res_rel,
                right_value=res_sha,
                detail="status.json results_sha256 disagrees with RESULTS.md on disk.",
            ))
        if overall_verdict is not None and results_headline is not None and overall_verdict != results_headline:
            conflicts.append(SourceConflict(
                code="VERDICT_SOURCE_CONFLICT",
                left_source=status_rel or dir_rel,
                left_value=overall_verdict,
                right_source=res_rel,
                right_value=results_headline,
                detail=(
                    f"status.json overall_verdict={overall_verdict!r} contradicts "
                    f"RESULTS.md headline verdict={results_headline!r}."
                ),
            ))
    else:
        coverage_gaps.append("MISSING_RESULTS_MD")

    # Collect ALL ERRATUM*.md and ADDENDUM*.md (sorted, content SHA-256 bound).
    for pattern, doc_kind in (("ERRATUM*.md", "erratum"), ("ADDENDUM*.md", "addendum")):
        for doc_path in sorted(exp_dir.glob(pattern)):
            if not doc_path.is_file():
                continue
            d_rel = _safe_rel_to_root(doc_path, repo_root) or str(doc_path)
            documents.append(LinkedDocument(
                kind=doc_kind,
                path=d_rel,
                sha256=sha256_file(doc_path),
            ))

    # Verify ALL FREEZE-SPEC*.json using authoritative mirror.freeze_locks.
    freeze_reports: list[FreezeLockReport] = []
    for sp in sorted(exp_dir.glob("FREEZE-SPEC*.json")):
        if not sp.is_file():
            continue
        f_rep = verify_freeze_spec(
            sp,
            repo_root,
            withheld_files=external_private_files,
        )
        freeze_reports.append(f_rep)
        if f_rep.withheld_declared:
            coverage_gaps.append(
                f"PRIVATE_FILES_WITHHELD:{len(f_rep.withheld_declared)}"
            )
        if not f_rep.ok:
            if f_rep.total_verified == 0:
                coverage_gaps.append(f"FREEZE_SPEC_ZERO_VERIFIED:{f_rep.spec_path}")
            if f_rep.mismatched:
                coverage_gaps.append(f"FREEZE_SPEC_MISMATCH:{f_rep.spec_path}")
            if f_rep.missing_required:
                coverage_gaps.append(f"FREEZE_SPEC_MISSING_REQUIRED:{f_rep.spec_path}")
            if f_rep.malformed:
                coverage_gaps.append(f"FREEZE_SPEC_MALFORMED:{f_rep.spec_path}")
            if f_rep.ambiguous:
                coverage_gaps.append(f"FREEZE_SPEC_AMBIGUOUS:{f_rep.spec_path}")

    # Extract structured per-gate/metric rows from adjacent report JSONs.
    report_paths: list[Path] = []
    report_paths.extend(sorted(exp_dir.glob("*report*.json")))
    results_dir = exp_dir / "results"
    if results_dir.is_dir():
        report_paths.extend(sorted(results_dir.glob("*.json")))
    seen_reports: set[Path] = set()
    gate_metrics: list[GateMetric] = []
    for rp in report_paths:
        rp_res = rp.resolve()
        if rp_res in seen_reports or not rp.is_file():
            continue
        seen_reports.add(rp_res)
        r_data, _ = _read_json_no_floats(rp)
        if isinstance(r_data, dict):
            rp_rel = _safe_rel_to_root(rp, repo_root) or str(rp)
            gate_metrics.extend(_extract_gate_metrics_from_report(rp_rel, r_data))

    return EmpiricalPacket(
        anchor_dir=dir_rel,
        experiment_id=experiment_id,
        status_manifest_present=status_present,
        status_manifest_path=status_rel,
        status_manifest_sha256=status_sha,
        status_manifest_integrity_ok=status_integrity_ok,
        standing=standing,
        overall_verdict=overall_verdict,
        results_headline_verdict=results_headline,
        quarantined=quarantined,
        declared_caveats=declared_caveats,
        external_private_files=external_private_files,
        documents=tuple(documents),
        freeze_reports=tuple(freeze_reports),
        gate_metrics=tuple(gate_metrics),
        conflicts=tuple(conflicts),
        coverage_gaps=tuple(coverage_gaps),
    )


def acquire_empirical_packet(
    anchor_paths: Sequence[str | Path],
    *,
    repo_root: Path | None = None,
) -> EvidencePacket:
    """Acquire an `EvidencePacket` for one or more empirical anchor paths."""
    root = (repo_root if repo_root is not None else Path(__file__).resolve().parents[2]).resolve()
    cleaned_anchors = tuple(str(a) for a in anchor_paths)
    if not cleaned_anchors:
        return _seal_packet(EvidencePacket(
            schema=EVIDENCE_PACKET_SCHEMA,
            kind="empirical",
            anchor_paths=(),
            missing_anchors=(),
            empirical=(),
            formal=None,
            conflicts=(),
            coverage_gaps=("NO_ANCHOR_PATHS",),
            evidence="unverified",
            packet_sha256="",
        ))

    missing_anchors: list[str] = []
    seen_dirs: set[Path] = set()
    emp_packets: list[EmpiricalPacket] = []

    for raw in cleaned_anchors:
        cleaned = _clean_anchor_path(raw)
        if not cleaned:
            missing_anchors.append(raw)
            continue
        p = (root / cleaned).resolve()
        try:
            p.relative_to(root)
        except ValueError:
            missing_anchors.append(raw)
            continue
        if not p.exists():
            missing_anchors.append(raw)
            continue
        exp_dir = _climb_to_experiment_dir(p, root)
        if exp_dir in seen_dirs:
            continue
        seen_dirs.add(exp_dir)
        emp_packets.append(_collect_empirical_dir(exp_dir, root))

    all_conflicts: list[SourceConflict] = []
    all_gaps: list[str] = []
    if missing_anchors:
        all_gaps.append(f"MISSING_ANCHORS:{len(missing_anchors)}")
    for ep in emp_packets:
        all_conflicts.extend(ep.conflicts)
        all_gaps.extend(ep.coverage_gaps)

    if all_conflicts:
        evidence = "conflict"
    elif (
        emp_packets
        and not missing_anchors
        and all(
            ep.status_manifest_present
            and ep.status_manifest_integrity_ok is True
            and all(fr.ok for fr in ep.freeze_reports)
            for ep in emp_packets
        )
    ):
        evidence = "verified"
    else:
        evidence = "unverified"

    return _seal_packet(EvidencePacket(
        schema=EVIDENCE_PACKET_SCHEMA,
        kind="empirical",
        anchor_paths=cleaned_anchors,
        missing_anchors=tuple(missing_anchors),
        empirical=tuple(emp_packets),
        formal=None,
        conflicts=tuple(all_conflicts),
        coverage_gaps=tuple(all_gaps),
        evidence=evidence,
        packet_sha256="",
    ))


def _resolve_phi_export_decl(
    phi_export: Mapping[str, Any],
    declaration: str | None,
) -> tuple[bool, list[str], dict[str, Any] | None]:
    if "declarations" in phi_export and isinstance(phi_export.get("declarations"), list):
        decls = phi_export["declarations"]
        if phi_export.get("elaborated") is not True:
            return False, ["phi_export_bundle_not_elaborated"], None
        if declaration is not None:
            matches = [
                d for d in decls
                if isinstance(d, dict) and d.get("declName") == declaration.strip()
            ]
            if not matches:
                return False, [f"phi_export_missing_target_decl:{declaration.strip()}"], None
            if len(matches) > 1:
                return False, [f"phi_export_duplicate_target_decl:{declaration.strip()}"], None
            target_decl = matches[0]
        else:
            if len(decls) != 1 or not isinstance(decls[0], dict):
                return False, ["phi_export_requires_exact_target_decl"], None
            target_decl = decls[0]
        return validate_phi_export_decl(target_decl, expected_decl_name=declaration)
    return validate_phi_export_decl(dict(phi_export), expected_decl_name=declaration)


def acquire_formal_packet(
    anchor_paths: Sequence[str | Path],
    *,
    declaration: str | None = None,
    receipt: dict[str, Any] | str | Path | None = None,
    phi_export: Mapping[str, Any] | None = None,
    ndjson_path: Path | str | None = None,
    repo_root: Path | None = None,
    require_current_tree: bool = True,
    require_zero_axioms: bool = False,
) -> EvidencePacket:
    """Acquire a formal `EvidencePacket` using ONLY low-level `second_checker` helpers.

    Guarantees:
    - Bare string checker names (e.g. `"nanoda_bin"` without a receipt JSON) classify
      strictly as `SUPPLIED_UNVERIFIED` (`evidence="unverified"`).
    - Unsigned caller-supplied receipt JSONs are capped strictly at `DIGEST_CONSISTENT`
      with `evidence="caller_declared"`, NEVER `LIVE_INDEPENDENTLY_RECHECKED`.
    - Malformed `phi_export` binder/axiom records are rejected via
      `mirror.lean_obligations.validate_phi_export_decl`.
    """
    cleaned_anchors = tuple(str(a) for a in anchor_paths)
    missing_anchors: list[str] = []
    header_sha: str | None = None
    coverage_gaps: list[str] = []
    conflicts: list[SourceConflict] = []
    # A path that cannot be resolved (a symlink loop, say) is reported as a conflict, never raised.
    path_unresolvable = False
    try:
        root = (repo_root if repo_root is not None else Path(__file__).resolve().parents[2]).resolve()
    except (OSError, RuntimeError) as exc:
        root = repo_root if repo_root is not None else Path(__file__).parents[2]
        path_unresolvable = True
        conflicts.append(SourceConflict(
            code=FORMAL_PATH_UNRESOLVABLE,
            left_source="repo_root",
            left_value=str(root),
            right_source="filesystem",
            right_value="UNRESOLVABLE",
            detail=f"Cannot resolve repo_root ({type(exc).__name__}: {exc}).",
        ))

    resolved_sources: list[Path] = []
    for raw in cleaned_anchors:
        cleaned = _clean_anchor_path(raw)
        if not cleaned:
            missing_anchors.append(raw)
            continue
        try:
            p = (root / cleaned).resolve()
        except (OSError, RuntimeError) as exc:
            missing_anchors.append(raw)
            path_unresolvable = True
            conflicts.append(SourceConflict(
                code=FORMAL_PATH_UNRESOLVABLE,
                left_source="anchor_path",
                left_value=raw,
                right_source="filesystem",
                right_value="UNRESOLVABLE",
                detail=f"Cannot resolve formal anchor {raw!r} ({type(exc).__name__}: {exc}).",
            ))
            continue
        try:
            p.relative_to(root)
        except ValueError:
            missing_anchors.append(raw)
            continue
        if not p.is_file():
            missing_anchors.append(raw)
            continue
        resolved_sources.append(p)

    # Extract declaration header SHA-256 directly from Lean source when requested.
    if declaration and resolved_sources:
        lean_sources = [p for p in resolved_sources if p.suffix == ".lean"]
        if lean_sources:
            try:
                hdr = extract_lean_declaration_statement_sha256(lean_sources[0], declaration.strip())
                header_sha = str(hdr["formal_statement_sha256"])
            except (OSError, ValueError) as exc:
                coverage_gaps.append(f"HEADER_EXTRACT_FAILED:{type(exc).__name__}")

    # Validate optional PhiExport bundle/declaration strictly.
    phi_valid: bool | None = None
    phi_errors: tuple[str, ...] = ()
    phi_axioms: tuple[str, ...] = ()
    phi_binders: tuple[dict[str, Any], ...] = ()
    phi_concl: str | None = None
    if phi_export is not None:
        ok_phi, errs_phi, summary = _resolve_phi_export_decl(phi_export, declaration)
        phi_valid = ok_phi
        phi_errors = tuple(errs_phi)
        if summary is not None:
            phi_axioms = tuple(summary["axioms"])
            phi_binders = tuple(summary["binders"])
            phi_concl = summary["conclusionPretty"]
        else:
            coverage_gaps.append("PHI_EXPORT_REJECTED")

    # Classify receipt input honestly.
    checker_label: str | None = None
    receipt_schema: str | None = None
    receipt_digest_valid: bool | None = None
    source_bound = header_sha is not None
    export_bound = False
    live_rechecked = False
    axioms_observed: tuple[str, ...] = phi_axioms
    error_code: str | None = None
    note = ""
    proof_standing = "SUPPLIED_UNVERIFIED"
    evidence = "unverified"

    receipt_obj: dict[str, Any] | None = None
    if isinstance(receipt, str):
        stripped = receipt.strip()
        # Distinguish a file path pointing to an existing JSON file from a bare checker label.
        cand_path = Path(stripped)
        if not cand_path.is_absolute():
            cand_path = root / stripped
        if cand_path.is_file() and cand_path.suffix.lower() == ".json":
            loaded, lerr = _read_json_no_floats(cand_path)
            if isinstance(loaded, dict):
                receipt_obj = loaded
            else:
                error_code = lerr or "RECEIPT_NOT_DICT"
                note = "Receipt JSON file could not be parsed as an object."
        else:
            checker_label = stripped or None
            error_code = "BARE_CHECKER_NAME_WITHOUT_RECEIPT"
            note = (
                f"Bare checker label {stripped!r} without a verified receipt JSON "
                "remains SUPPLIED_UNVERIFIED."
            )
            coverage_gaps.append("NO_STRUCTURED_RECEIPT")
    elif isinstance(receipt, Path):
        cand_path = receipt if receipt.is_absolute() else (root / receipt)
        if cand_path.is_file():
            loaded, lerr = _read_json_no_floats(cand_path)
            if isinstance(loaded, dict):
                receipt_obj = loaded
            else:
                error_code = lerr or "RECEIPT_NOT_DICT"
                note = "Receipt JSON file could not be parsed as an object."
        else:
            error_code = "RECEIPT_FILE_MISSING"
            note = f"Receipt file not found: {receipt}"
            coverage_gaps.append("RECEIPT_FILE_MISSING")
    elif isinstance(receipt, dict):
        receipt_obj = receipt
    elif receipt is None:
        error_code = "NO_RECEIPT_SUPPLIED"
        note = "No receipt supplied; proof standing remains SUPPLIED_UNVERIFIED."
        coverage_gaps.append("NO_STRUCTURED_RECEIPT")
    else:
        error_code = "INVALID_RECEIPT_TYPE"
        note = f"Unsupported receipt type: {type(receipt).__name__}"

    if receipt_obj is not None:
        receipt_schema = (
            str(receipt_obj.get("schema"))
            if isinstance(receipt_obj.get("schema"), str)
            else None
        )
        raw_checker = receipt_obj.get("checker")
        if isinstance(raw_checker, str) and raw_checker.strip():
            checker_label = raw_checker.strip()

        if receipt_schema in (NANODA_V3_MODULE_SCHEMA, NANODA_V3_BUNDLE_SCHEMA):
            tools_obj = receipt_obj.get("tools")
            if isinstance(tools_obj, dict) and isinstance(tools_obj.get("nanoda_bin"), str):
                checker_label = tools_obj["nanoda_bin"].strip() or "nanoda_bin"
            elif not checker_label:
                checker_label = "nanoda_bin"
            v3_res = validate_nanoda_v3_receipt(
                receipt_obj,
                repo_root=root,
                expected_target=declaration,
                require_zero_axioms=True,
            )
            axioms_observed = tuple(v3_res.get("observed_axioms") or ()) or phi_axioms
            error_code = str(v3_res.get("reason_code") or "INVALID_RECEIPT_SCHEMA")
            note = str(v3_res.get("detail") or "")
            if error_code == "CALLER_DECLARED_DIGEST_CONSISTENT":
                # Unsigned caller-supplied v3 receipt: strictly capped at DIGEST_CONSISTENT
                # / caller_declared — NEVER LIVE_INDEPENDENTLY_RECHECKED or DING.
                proof_standing = "DIGEST_CONSISTENT"
                evidence = "caller_declared"
                receipt_digest_valid = True
                source_bound = True
                export_bound = phi_valid is True
                live_rechecked = False
                coverage_gaps.append("UNSIGNED_CALLER_RECEIPT_NOT_LIVE_RECHECKED")
                if v3_res.get("entry_status") == "IMPORT_ONLY":
                    # A re-export barrel has no proof object: its receipt vouches for no proof.
                    coverage_gaps.append("IMPORT_ONLY_BARREL_NOT_PROOF_CHECKED")
            elif v3_res.get("tampered") is True:
                proof_standing = "SUPPLIED_UNVERIFIED"
                evidence = "conflict"
                receipt_digest_valid = False
                conflicts.append(SourceConflict(
                    code=error_code,
                    left_source="supplied_receipt",
                    left_value=error_code,
                    right_source="on_disk_or_bundle_digest",
                    right_value="MISMATCH",
                    detail=note,
                ))
            elif (
                error_code in NANODA_V3_CONTRADICTED_REASON_CODES
                or v3_res.get("blocks_action") is True
            ):
                proof_standing = str(v3_res.get("proof_standing") or "SUPPLIED_UNVERIFIED")
                evidence = "conflict"
                receipt_digest_valid = False
            else:
                proof_standing = "SUPPLIED_UNVERIFIED"
                evidence = "unverified"
                receipt_digest_valid = False
        elif receipt_schema != SECOND_CHECKER_RECEIPT_SCHEMA:
            error_code = "INVALID_RECEIPT_SCHEMA"
            note = "Supplied receipt object lacks canonical second-checker receipt schema."
            proof_standing = "SUPPLIED_UNVERIFIED"
            evidence = "unverified"
        elif is_non_independent_checker(checker_label) or not is_independent_lean_checker(checker_label):
            error_code = "NON_INDEPENDENT_CHECKER"
            note = f"Checker {checker_label!r} is not an independent external Lean kernel."
            proof_standing = "SUPPLIED_UNVERIFIED"
            evidence = "unverified"
        else:
            ndj = Path(ndjson_path) if ndjson_path is not None else None
            ver = verify_second_checker_receipt(
                receipt_obj,
                repo_root=root if resolved_sources else None,
                expected_target=declaration,
                require_zero_axioms=require_zero_axioms,
                ndjson_path=ndj,
                require_current_tree=require_current_tree,
            )
            axioms_observed = ver.axioms_observed or phi_axioms
            error_code = ver.error_code
            note = ver.note
            receipt_digest_valid = ver.error_code != "RECEIPT_DIGEST_TAMPERED" and ver.valid
            if ver.valid:
                # Unsigned caller-supplied receipt JSONs are strictly capped at DIGEST_CONSISTENT
                # with evidence="caller_declared", NEVER LIVE_INDEPENDENTLY_RECHECKED.
                proof_standing = "DIGEST_CONSISTENT"
                evidence = "caller_declared"
                source_bound = bool(resolved_sources) or source_bound
                export_bound = (ndj is not None and ndj.is_file()) or (phi_valid is True)
                live_rechecked = False
                coverage_gaps.append("UNSIGNED_CALLER_RECEIPT_NOT_LIVE_RECHECKED")
            else:
                proof_standing = "SUPPLIED_UNVERIFIED"
                evidence = "conflict" if ver.tampered else "unverified"
                if ver.tampered:
                    conflicts.append(SourceConflict(
                        code="RECEIPT_TAMPER_OR_MISMATCH",
                        left_source="supplied_receipt",
                        left_value=ver.error_code,
                        right_source="canonical_verifier",
                        right_value="REJECTED",
                        detail=ver.note,
                    ))

    if phi_valid is False:
        evidence = "conflict"
        conflicts.append(SourceConflict(
            code="PHI_EXPORT_INVALID",
            left_source="phi_export",
            left_value=",".join(phi_errors[:4]),
            right_source=declaration or "<unspecified>",
            right_value="REJECTED",
            detail="Supplied PhiExport record failed strict validation.",
        ))

    if missing_anchors:
        coverage_gaps.append(f"MISSING_ANCHORS:{len(missing_anchors)}")
    if path_unresolvable:
        evidence = "conflict"

    formal_pkt = FormalPacket(
        declaration=declaration,
        anchor_paths=cleaned_anchors,
        checker_label=checker_label,
        proof_standing=proof_standing,
        evidence=evidence,
        receipt_schema=receipt_schema,
        receipt_digest_valid=receipt_digest_valid,
        source_bound=source_bound,
        export_bound=export_bound,
        live_rechecked=live_rechecked,
        header_sha256=header_sha,
        axioms_observed=axioms_observed,
        binders=phi_binders,
        conclusion_pretty=phi_concl,
        phi_export_valid=phi_valid,
        phi_export_errors=phi_errors,
        error_code=error_code,
        note=note,
        coverage_gaps=tuple(coverage_gaps),
    )

    return _seal_packet(EvidencePacket(
        schema=EVIDENCE_PACKET_SCHEMA,
        kind="formal",
        anchor_paths=cleaned_anchors,
        missing_anchors=tuple(missing_anchors),
        empirical=(),
        formal=formal_pkt,
        conflicts=tuple(conflicts),
        coverage_gaps=tuple(coverage_gaps),
        evidence=evidence,
        packet_sha256="",
    ))
