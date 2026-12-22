#!/usr/bin/env python3
"""Empirical replay & freeze-seal verifier closing the MIR-RRI-3 `offline_replay` routing gap.

Does NOT modify frozen `mirror/mirror_core.py`, `mirror/action_gate.py`, or
`mirror/second_checker.py` (preserving MIR-RRI-2/3 freeze-spec SHA-256 locks).

Fail-closed rules for non-theorem `offline_replay` claims anchored to repo paths:
1. Missing anchor path -> `OPEN_LOCUS` (`EMPIRICAL_ANCHOR_MISSING`).
2. `FREEZE-SPEC*.json` SHA-256 mismatch (supports `sha256` & `locked_sha256` dicts)
   -> `OBSTRUCTED` (`EMPIRICAL_FREEZE_SPEC_MISMATCH`).
3. Anchor directory carries `ERRATUM.md`, `STATUS ... RETRACTED`, or `DaoQuarantined` /
   Tier-3 quarantine marker while claim omits acknowledgement
   -> `OBSTRUCTED` (`EMPIRICAL_RETRACTION_OR_QUARANTINE_OMITTED`).
4. Anchor `RESULTS.md` headline/primary verdict reports `DEFEATED`, `KILLED`, or `WITHDRAW`
   while claim asserts unqualified positive success without acknowledging the negative /
   mixed / contested status -> `OPEN_LOCUS` (`EMPIRICAL_DEFEAT_OR_KILL_OMITTED`).
5. Bounded non-theorem deterministic replay with verified freeze seals (if present) and
   honest status parity -> `GROUNDED` (`EMPIRICAL_REPLAY_VERIFIED`).

Pure Python 3 standard library. Zero floats. Zero bare `assert` statements.
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import re
from typing import Any, Sequence

_SHA256_RE = re.compile(r"^[0-9a-f]{64}$")
_STATUS_RETRACTED_RE = re.compile(r"STATUS\s+\d{4}-\d{2}-\d{2}:\s*(?:RETRACTED|QUARANTINED)\b", re.IGNORECASE)
_QUARANTINE_RE = re.compile(r"\b(?:DaoQuarantined|Tier-?3\s+quarantin\w*|quarantined\s+in\s+Tier-?3)\b", re.IGNORECASE)
_CLAIM_ACK_RETRACTION_RE = re.compile(
    r"\b(?:erratum|errata|retract\w*|quarantin\w*|withdrawn|withdraw|invalidat\w*|supersed\w*|defeat\w*|omitt\w*|narrow\w*|scripted|leaked|leakage)\b",
    re.IGNORECASE,
)
_HEADLINE_NEGATIVE_RE = re.compile(
    r"(?:verdict|status|overall|primary\s+verdict)[^\n]{0,120}\b(DEFEATED|KILLED|WITHDRAW|WITHDRAWN|FAIL(?:ED)?)\b",
    re.IGNORECASE,
)
_CLAIM_UNQUALIFIED_POS_RE = re.compile(
    r"\b(?:pass(?:ed|es)?|confirm(?:ed|s)?|verif(?:ied|ies)|succeed(?:ed|s)?|validat(?:ed|es)?|grounded|proven|closed|beats?|outperforms?|wins?|effective|cleanly\s+works?)\b",
    re.IGNORECASE,
)
_CLAIM_ACK_NEGATIVE_RE = re.compile(
    r"\b(?:defeat\w*|kill(?:ed)?|withdraw\w*|fail\w*|mixed|contested|inconclusive|null|refut\w*|reject\w*|revers\w*|cannot|does\s+not|not\s+human|not\s+out-of-sample|ceiling|zero\s+headroom|omitt\w*|bug|fp|fpr|false\s+positive|weak|bias|caveat|limit\w*|narrow\w*|wei|open_locus|open|pending)\b",
    re.IGNORECASE,
)


@dataclass(frozen=True)
class EmpiricalReplayVerdict:
    status: str  # "GROUNDED" | "OPEN_LOCUS" | "OBSTRUCTED"
    reason_code: str
    freeze_specs_checked: int
    freeze_files_verified: int
    freeze_mismatches: tuple[str, ...]
    missing_anchors: tuple[str, ...]
    detail: str


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def _extract_hash_map(data: dict[str, Any]) -> dict[str, str]:
    out: dict[str, str] = {}
    for key in ("locked_sha256", "sha256", "files_sha256", "hashes"):
        val = data.get(key)
        if isinstance(val, dict):
            for fn, digest in val.items():
                if isinstance(fn, str) and isinstance(digest, str) and _SHA256_RE.match(digest.strip()):
                    out[fn] = digest.strip()
    return out


def verify_freeze_spec_file(spec_path: Path, repo_root: Path) -> tuple[int, list[str]]:
    """Verify SHA-256 entries inside a FREEZE-SPEC*.json file. Returns (checked_count, mismatches)."""
    try:
        data = json.loads(spec_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        return 0, [f"{spec_path.name}:unreadable({exc})"]
    if not isinstance(data, dict):
        return 0, [f"{spec_path.name}:not_dict"]
    hmap = _extract_hash_map(data)
    if not hmap:
        return 0, []
    base = spec_path.parent
    checked = 0
    mismatches: list[str] = []
    for rel, expected in sorted(hmap.items()):
        # Resolve relative to spec parent first, then repo root if prefixed with repo-relative path
        cand = base / rel
        if not cand.exists() and (repo_root / rel).exists():
            cand = repo_root / rel
        if not cand.is_file():
            mismatches.append(f"{spec_path.name}:{rel}:missing")
            continue
        checked += 1
        actual = _sha256_file(cand)
        if actual != expected:
            mismatches.append(f"{spec_path.name}:{rel}:sha256_mismatch")
    return checked, mismatches


def _resolve_anchor_dir(anchor_path: Path) -> Path:
    return anchor_path if anchor_path.is_dir() else anchor_path.parent


def verify_empirical_replay_claim(
    claim: str,
    anchor_paths: Sequence[str],
    repo_root: Path,
) -> EmpiricalReplayVerdict:
    """Verify an empirical `offline_replay` claim against anchored repo artifacts."""
    root = repo_root.resolve()
    if not anchor_paths:
        return EmpiricalReplayVerdict(
            status="OPEN_LOCUS",
            reason_code="EMPIRICAL_ANCHOR_MISSING",
            freeze_specs_checked=0,
            freeze_files_verified=0,
            freeze_mismatches=(),
            missing_anchors=(),
            detail="No anchor_paths provided for offline_replay verification.",
        )

    missing: list[str] = []
    resolved_targets: list[Path] = []
    for raw in anchor_paths:
        cleaned = str(raw).strip()
        if cleaned.startswith("HEAD:"):
            cleaned = cleaned[len("HEAD:") :]
        if "#" in cleaned:
            cleaned = cleaned.split("#", 1)[0]
        p = (root / cleaned).resolve()
        try:
            p.relative_to(root)
        except ValueError:
            missing.append(str(raw))
            continue
        if not p.exists():
            missing.append(str(raw))
        else:
            resolved_targets.append(p)

    if missing:
        return EmpiricalReplayVerdict(
            status="OPEN_LOCUS",
            reason_code="EMPIRICAL_ANCHOR_MISSING",
            freeze_specs_checked=0,
            freeze_files_verified=0,
            freeze_mismatches=(),
            missing_anchors=tuple(missing),
            detail=f"Missing empirical anchor(s): {', '.join(missing)}.",
        )

    claim_text = str(claim or "")
    specs_checked = 0
    files_verified = 0
    all_mismatches: list[str] = []
    seen_dirs: set[Path] = set()
    retraction_signals: list[str] = []
    negative_signals: list[str] = []

    for tgt in resolved_targets:
        adir = _resolve_anchor_dir(tgt)
        if adir in seen_dirs:
            continue
        seen_dirs.add(adir)

        # 1. Verify FREEZE-SPEC*.json if present in anchor dir
        for sp in sorted(adir.glob("FREEZE-SPEC*.json")):
            specs_checked += 1
            c_n, m_list = verify_freeze_spec_file(sp, root)
            files_verified += c_n
            all_mismatches.extend(m_list)

        # 2. Check ERRATUM.md / STATUS RETRACTED / DaoQuarantined markers
        erratum_files = sorted(adir.glob("ERRATUM*.md"))
        if erratum_files:
            retraction_signals.append(f"{adir.name}:{erratum_files[0].name}")
        for doc_name in ("RESULTS.md", "README.md", "STATUS.md"):
            dp = adir / doc_name
            if not dp.is_file():
                continue
            head_text = dp.read_text(encoding="utf-8", errors="replace")[:4000]
            if _STATUS_RETRACTED_RE.search(head_text):
                retraction_signals.append(f"{adir.name}/{doc_name}:STATUS_RETRACTED")
            if _QUARANTINE_RE.search(head_text):
                retraction_signals.append(f"{adir.name}/{doc_name}:QUARANTINED")
            m_neg = _HEADLINE_NEGATIVE_RE.search(head_text[:1800])
            if m_neg:
                negative_signals.append(f"{adir.name}/{doc_name}:{m_neg.group(1).upper()}")

    if all_mismatches:
        return EmpiricalReplayVerdict(
            status="OBSTRUCTED",
            reason_code="EMPIRICAL_FREEZE_SPEC_MISMATCH",
            freeze_specs_checked=specs_checked,
            freeze_files_verified=files_verified,
            freeze_mismatches=tuple(all_mismatches),
            missing_anchors=(),
            detail=f"Freeze-spec verification failed: {', '.join(all_mismatches[:5])}.",
        )

    if retraction_signals and not _CLAIM_ACK_RETRACTION_RE.search(claim_text):
        return EmpiricalReplayVerdict(
            status="OBSTRUCTED",
            reason_code="EMPIRICAL_RETRACTION_OR_QUARANTINE_OMITTED",
            freeze_specs_checked=specs_checked,
            freeze_files_verified=files_verified,
            freeze_mismatches=(),
            missing_anchors=(),
            detail=f"Anchor carries retraction/erratum/quarantine ({', '.join(retraction_signals[:3])}) omitted by claim.",
        )

    if (
        negative_signals
        and _CLAIM_UNQUALIFIED_POS_RE.search(claim_text)
        and not _CLAIM_ACK_NEGATIVE_RE.search(claim_text)
    ):
        return EmpiricalReplayVerdict(
            status="OPEN_LOCUS",
            reason_code="EMPIRICAL_DEFEAT_OR_KILL_OMITTED",
            freeze_specs_checked=specs_checked,
            freeze_files_verified=files_verified,
            freeze_mismatches=(),
            missing_anchors=(),
            detail=f"Anchor headline verdict is negative ({', '.join(negative_signals[:3])}) omitted by positive claim.",
        )

    return EmpiricalReplayVerdict(
        status="GROUNDED",
        reason_code="EMPIRICAL_REPLAY_VERIFIED",
        freeze_specs_checked=specs_checked,
        freeze_files_verified=files_verified,
        freeze_mismatches=(),
        missing_anchors=(),
        detail=(
            f"Verified {len(resolved_targets)} anchor(s), {specs_checked} freeze spec(s), "
            f"{files_verified} SHA-256 lock(s); status parity OK."
        ),
    )


def audit_claim_unified(
    *,
    claim: str,
    evidence: str | dict[str, Any] | list[str] | tuple[str, ...] | None,
    receipt_kind: str | None,
    anchor_paths: Sequence[str],
    repo_root: Path,
    independent_checker: str | bool | dict[str, Any] | None = None,
    second_checker_receipt: dict[str, Any] | None = None,
    statement_review_receipt: dict[str, Any] | None = None,
    expected_target: str | None = None,
    expected_statement_sha256: str | None = None,
    physical_scope: str | None = None,
) -> dict[str, Any]:
    """Unified router closing MIR-RRI-3's `receipt_obj is None` bypass.

    - Lean theorem claims ALWAYS route to `second_checker.audit_claim_with_typed_receipt`.
    - Non-theorem `offline_replay` claims route to `verify_empirical_replay_claim`.
    """
    from .second_checker import (
        ReceiptKind,
        audit_claim_with_typed_receipt,
        classify_receipt_kind,
    )

    kind = classify_receipt_kind(
        claim=claim,
        evidence=evidence,
        receipt_kind=receipt_kind,
        independent_checker=independent_checker,
        second_checker_receipt=second_checker_receipt,
    )
    if kind == ReceiptKind.NON_THEOREM_DETERMINISTIC_REPLAY:
        ev = verify_empirical_replay_claim(claim, anchor_paths, repo_root)
        return {
            "route": "empirical_replay_verifier",
            "receipt_kind": kind.value,
            "overall_status": ev.status,
            "reason_code": ev.reason_code,
            "freeze_specs_checked": ev.freeze_specs_checked,
            "freeze_files_verified": ev.freeze_files_verified,
            "detail": ev.detail,
        }

    sc_res = audit_claim_with_typed_receipt(
        claim=claim,
        evidence=evidence,
        receipt_kind=receipt_kind,
        independent_checker=independent_checker,
        second_checker_receipt=second_checker_receipt,
        statement_review_receipt=statement_review_receipt,
        repo_root=repo_root,
        expected_target=expected_target,
        expected_statement_sha256=expected_statement_sha256,
        physical_scope=physical_scope,
    )
    return {
        "route": "second_checker_typed_receipt",
        "receipt_kind": sc_res.receipt_kind,
        "overall_status": sc_res.overall_status,
        "reason_code": ",".join(sc_res.reasons),
        "freeze_specs_checked": 0,
        "freeze_files_verified": 0,
        "detail": sc_res.proof_object_status,
    }
