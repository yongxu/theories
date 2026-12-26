"""Typed empirical verdict manifest schema and verifier (`empirical-verdict-manifest/v1`).

Provides tamper-evident, exact-hash-verified `status.json` manifests for active
`empirical/` suites so `mirror/boundary_gate.py` can check claim-vs-verdict parity
without fragile markdown regex scraping.

Pure Python 3.11+ standard library only; safe under `python3 -B -O`:
- ZERO bare `assert` statements
- ZERO floating-point math (exact `int`, `Fraction`, canonical SHA-256 digests)
- Rejects floats and non-finite constants when parsing `status.json`.
"""

from __future__ import annotations

from dataclasses import asdict, dataclass
import hashlib
import json
from pathlib import Path
import re
from typing import Any, Sequence

from mirror.verifiers.freeze_locks import verify_freeze_spec as _verify_freeze_spec_authoritative

STATUS_MANIFEST_SCHEMA = "empirical-verdict-manifest/v1"

VALID_STANDINGS: tuple[str, ...] = (
    "external-world",
    "external-model",
    "author-built",
)

VALID_OVERALL_VERDICTS: tuple[str, ...] = (
    "PASS",
    "DEFEATED",
    "KILLED",
    "WITHDRAW",
    "MIXED",
    "INCONCLUSIVE",
    "PARTIAL",
    "WEI",
    "QUARANTINED",
)

NEGATIVE_VERDICTS: frozenset[str] = frozenset(
    {"DEFEATED", "KILLED", "WITHDRAW", "QUARANTINED"}
)
UNCERTAIN_OR_MIXED_VERDICTS: frozenset[str] = frozenset(
    {"MIXED", "INCONCLUSIVE", "PARTIAL", "WEI"}
)

FREEZE_HASH_DICT_KEYS: tuple[str, ...] = (
    "locked_sha256",
    "sha256",
    "files_sha256",
    "hashes",
    "frozen_files_sha256",
    "local_files_sha256",
    "locked_data_sha256",
    "locked_files_sha256",
    "locked_file_sha256",
    "file_sha256",
    "code_sha256",
    "upstream_readonly_sha256",
)

_SHA256_HEX_RE = re.compile(r"^[0-9a-f]{64}$")
DEFAULT_REPO_ROOT = Path(__file__).resolve().parents[2]


@dataclass(frozen=True)
class StatusVerificationResult:
    """Deterministic verification outcome for an `empirical-verdict-manifest/v1` file."""

    valid: bool
    reason_code: str
    status_path: str
    experiment_id: str
    standing: str
    overall_verdict: str
    quarantined: bool
    erratum_present: bool
    erratum_path: str | None
    freeze_spec_path: str | None
    freeze_files_verified: int
    external_private_files_skipped: tuple[str, ...]
    declared_caveats: tuple[str, ...]
    mismatches: tuple[str, ...]
    detail: str
    manifest: dict[str, Any] | None = None

    def to_dict(self) -> dict[str, Any]:
        out = asdict(self)
        out["external_private_files_skipped"] = list(self.external_private_files_skipped)
        out["declared_caveats"] = list(self.declared_caveats)
        out["mismatches"] = list(self.mismatches)
        return out


def _reject_float_constant(raw: str) -> Any:
    raise ValueError(
        f"floating-point or non-finite JSON literal forbidden in status.json: {raw!r}"
    )


def _is_sha256_hex(val: Any) -> bool:
    return isinstance(val, str) and bool(_SHA256_HEX_RE.fullmatch(val))


def sha256_file(path: Path) -> str:
    """Compute lowercase SHA-256 hex digest of a file using fixed-size reads."""
    digest = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            digest.update(chunk)
    return digest.hexdigest()


def compute_manifest_sha256(manifest: dict[str, Any]) -> str:
    """Canonical SHA-256 self-digest excluding the `manifest_sha256` key."""
    payload = {k: v for k, v in manifest.items() if k != "manifest_sha256"}
    encoded = json.dumps(
        payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False
    ).encode("utf-8")
    return hashlib.sha256(encoded).hexdigest()


def _resolve_within_root(root: Path, rel_path: str) -> Path | None:
    cleaned = rel_path.strip()
    if not cleaned or cleaned.startswith("/") or "\\" in cleaned:
        return None
    candidate = (root / cleaned).resolve()
    try:
        candidate.relative_to(root)
    except ValueError:
        return None
    return candidate


def _extract_freeze_hash_entries(data: dict[str, Any]) -> list[tuple[str, str, str]]:
    """Return `(key_name, rel_or_alias, expected_sha256)` entries from a freeze spec."""
    corpus_name = data.get("corpus_name")
    entries: list[tuple[str, str, str]] = []
    for key in FREEZE_HASH_DICT_KEYS:
        mapping = data.get(key)
        if not isinstance(mapping, dict):
            continue
        for rel, digest in sorted(mapping.items()):
            if not isinstance(rel, str) or not isinstance(digest, str):
                continue
            d_clean = digest.strip().lower()
            if not _is_sha256_hex(d_clean):
                continue
            target = (
                corpus_name
                if (rel == "corpus" and isinstance(corpus_name, str) and corpus_name.strip())
                else rel
            )
            entries.append((key, target, d_clean))
    return entries


def _resolve_freeze_target(
    base: Path,
    root: Path,
    target: str,
) -> Path | None:
    """Resolve a locked freeze-spec entry safely within `repo_root`.

    Search order:
    1. `base / target`
    2. `root / target`
    3. Unambiguous `base / "data" / target` for bare basenames (no `/`)
    4. Pre-cutover `experiments/<base.name>/<subpath>` remapped to `base / <subpath>`
    """
    if not target or target.startswith("/") or "\\" in target:
        return None

    candidates: list[Path] = [base / target, root / target]
    if "/" not in target:
        candidates.append(base / "data" / target)
    legacy_prefix = f"experiments/{base.name}/"
    if target.startswith(legacy_prefix):
        candidates.append(base / target[len(legacy_prefix) :])

    existing: list[Path] = []
    seen: set[Path] = set()
    for cand in candidates:
        resolved = cand.resolve()
        try:
            resolved.relative_to(root)
        except ValueError:
            continue
        if resolved in seen:
            continue
        seen.add(resolved)
        if resolved.is_file():
            existing.append(resolved)

    if not existing:
        return None
    # Direct base/root matches take strict precedence over data/ fallback.
    primary_direct = (base / target).resolve()
    if primary_direct in existing:
        return primary_direct
    root_direct = (root / target).resolve()
    if root_direct in existing:
        return root_direct
    if len(existing) == 1:
        return existing[0]
    return None


def _is_declared_private(
    raw_rel: str,
    declared_private: frozenset[str],
    base: Path,
    root: Path,
) -> bool:
    if raw_rel in declared_private:
        return True
    try:
        base_rel = base.relative_to(root).as_posix()
        if raw_rel.startswith(base_rel + "/"):
            stripped = raw_rel[len(base_rel) + 1 :]
            if stripped in declared_private:
                return True
    except ValueError:
        pass
    return False


def _verify_freeze_spec_locks(
    spec_path: Path,
    root: Path,
    declared_private: frozenset[str],
) -> tuple[int, list[str], list[str]]:
    """Verify SHA-256 locks (working-tree and `code_snapshot_pins`) inside `FREEZE-SPEC*.json`.

    Returns `(files_verified, external_private_skipped, mismatches)`.
    """
    try:
        data = json.loads(spec_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        return 0, [], [f"{spec_path.name}:unreadable({exc})"]
    if not isinstance(data, dict):
        return 0, [], [f"{spec_path.name}:not_dict"]

    entries = _extract_freeze_hash_entries(data)
    base = spec_path.parent
    verified = 0
    skipped: list[str] = []
    mismatches: list[str] = []

    for key_name, target, expected in entries:
        resolved = _resolve_freeze_target(base, root, target)
        if resolved is None:
            if _is_declared_private(target, declared_private, base, root):
                skipped.append(target)
                continue
            mismatches.append(f"{spec_path.name}:{key_name}:{target}:missing")
            continue
        actual = sha256_file(resolved)
        if actual != expected:
            mismatches.append(f"{spec_path.name}:{key_name}:{target}:sha256_mismatch")
            continue
        verified += 1

    if "code_snapshot_pins" in data:
        rep = _verify_freeze_spec_authoritative(
            spec_path,
            repo_root=root,
            withheld_files=declared_private,
        )
        for entry in rep.verified:
            if entry.section == "code_snapshot_pins":
                verified += 1
        for entry in rep.mismatched:
            if entry.section == "code_snapshot_pins":
                mismatches.append(f"{spec_path.name}:code_snapshot_pins:{entry.target}:{entry.reason}")
        for entry in rep.missing_required:
            if entry.section == "code_snapshot_pins":
                mismatches.append(f"{spec_path.name}:code_snapshot_pins:{entry.target}:{entry.reason}")
        for entry in rep.malformed:
            if entry.section == "code_snapshot_pins":
                mismatches.append(f"{spec_path.name}:code_snapshot_pins:{entry.target}:{entry.reason}")
        for item in rep.unsupported_layout:
            if "code_snapshot_pins" in item:
                mismatches.append(f"{spec_path.name}:{item}")

    return verified, skipped, mismatches


def build_status_manifest(
    *,
    experiment_id: str,
    standing: str,
    overall_verdict: str,
    results_path: str,
    repo_root: Path | None = None,
    freeze_spec_path: str | None = None,
    erratum_path: str | None = None,
    quarantined: bool = False,
    external_private_files: Sequence[str] = (),
    declared_caveats: Sequence[str] = (),
) -> dict[str, Any]:
    """Construct a canonically hashed `empirical-verdict-manifest/v1` dictionary."""
    root = (repo_root or DEFAULT_REPO_ROOT).resolve()
    exp_id = str(experiment_id).strip()
    if not exp_id:
        raise ValueError("experiment_id must be a non-empty string")
    if standing not in VALID_STANDINGS:
        raise ValueError(f"standing must be one of {VALID_STANDINGS}, got {standing!r}")
    if overall_verdict not in VALID_OVERALL_VERDICTS:
        raise ValueError(
            f"overall_verdict must be one of {VALID_OVERALL_VERDICTS}, got {overall_verdict!r}"
        )
    if not isinstance(quarantined, bool):
        raise ValueError("quarantined must be a strict bool")
    if overall_verdict == "QUARANTINED" and not quarantined:
        raise ValueError("overall_verdict='QUARANTINED' requires quarantined=True")

    res_file = _resolve_within_root(root, results_path)
    if res_file is None or not res_file.is_file():
        raise FileNotFoundError(f"results_path missing or outside repo_root: {results_path!r}")
    res_sha = sha256_file(res_file)

    freeze_sha: str | None = None
    norm_freeze: str | None = None
    if freeze_spec_path is not None:
        norm_freeze = freeze_spec_path.strip()
        fr_file = _resolve_within_root(root, norm_freeze)
        if fr_file is None or not fr_file.is_file():
            raise FileNotFoundError(
                f"freeze_spec_path missing or outside repo_root: {freeze_spec_path!r}"
            )
        freeze_sha = sha256_file(fr_file)

    norm_erratum: str | None = None
    if erratum_path is not None:
        norm_erratum = erratum_path.strip()
        er_file = _resolve_within_root(root, norm_erratum)
        if er_file is None or not er_file.is_file():
            raise FileNotFoundError(
                f"erratum_path missing or outside repo_root: {erratum_path!r}"
            )

    priv_list = [str(p).strip() for p in external_private_files if str(p).strip()]
    caveat_list = [str(c).strip() for c in declared_caveats if str(c).strip()]

    manifest: dict[str, Any] = {
        "schema": STATUS_MANIFEST_SCHEMA,
        "experiment_id": exp_id,
        "standing": standing,
        "overall_verdict": overall_verdict,
        "freeze_spec_path": norm_freeze,
        "freeze_spec_sha256": freeze_sha,
        "results_path": results_path.strip(),
        "results_sha256": res_sha,
        "erratum_path": norm_erratum,
        "quarantined": quarantined,
        "external_private_files": priv_list,
        "declared_caveats": caveat_list,
    }
    manifest["manifest_sha256"] = compute_manifest_sha256(manifest)
    return manifest


def write_status_manifest(
    manifest: dict[str, Any],
    out_path: Path,
) -> Path:
    """Write a canonical UTF-8 JSON `status.json` manifest."""
    out_path.parent.mkdir(parents=True, exist_ok=True)
    rendered = json.dumps(manifest, ensure_ascii=False, indent=2, sort_keys=True) + "\n"
    out_path.write_text(rendered, encoding="utf-8")
    return out_path


def find_status_manifest(anchor_path: str | Path, repo_root: Path | None = None) -> Path | None:
    """Return `<anchor_dir>/status.json` if it exists inside `repo_root`."""
    root = (repo_root or DEFAULT_REPO_ROOT).resolve()
    raw = str(anchor_path).strip()
    if raw.startswith("HEAD:"):
        raw = raw[len("HEAD:") :]
    if "#" in raw:
        raw = raw.split("#", 1)[0]
    p = (root / raw).resolve() if not Path(raw).is_absolute() else Path(raw).resolve()
    try:
        p.relative_to(root)
    except ValueError:
        return None
    if not p.exists():
        return None
    if p.is_file() and p.name == "status.json":
        return p
    adir = p if p.is_dir() else p.parent
    cand = adir / "status.json"
    return cand if cand.is_file() else None


def _fail_result(
    status_path_str: str,
    reason_code: str,
    detail: str,
    *,
    experiment_id: str = "",
    standing: str = "",
    overall_verdict: str = "",
    quarantined: bool = False,
    erratum_present: bool = False,
    erratum_path: str | None = None,
    freeze_spec_path: str | None = None,
    freeze_files_verified: int = 0,
    external_private_files_skipped: Sequence[str] = (),
    declared_caveats: Sequence[str] = (),
    mismatches: Sequence[str] = (),
    manifest: dict[str, Any] | None = None,
) -> StatusVerificationResult:
    return StatusVerificationResult(
        valid=False,
        reason_code=reason_code,
        status_path=status_path_str,
        experiment_id=experiment_id,
        standing=standing,
        overall_verdict=overall_verdict,
        quarantined=quarantined,
        erratum_present=erratum_present,
        erratum_path=erratum_path,
        freeze_spec_path=freeze_spec_path,
        freeze_files_verified=freeze_files_verified,
        external_private_files_skipped=tuple(external_private_files_skipped),
        declared_caveats=tuple(declared_caveats),
        mismatches=tuple(mismatches),
        detail=detail,
        manifest=manifest,
    )


def verify_status_manifest(
    status_path: Path | str,
    repo_root: Path | None = None,
) -> StatusVerificationResult:
    """Strictly verify an `empirical-verdict-manifest/v1` `status.json` manifest."""
    root = (repo_root or DEFAULT_REPO_ROOT).resolve()
    sp = Path(status_path)
    if not sp.is_absolute():
        sp = root / sp
    sp = sp.resolve()
    try:
        rel_sp = sp.relative_to(root).as_posix()
    except ValueError:
        return _fail_result(
            str(status_path),
            "STATUS_OUTSIDE_REPO_ROOT",
            f"status.json resolves outside repo_root: {status_path}",
        )

    if not sp.is_file():
        return _fail_result(
            rel_sp,
            "STATUS_MANIFEST_MISSING",
            f"status.json not found: {rel_sp}",
        )

    try:
        raw_text = sp.read_text(encoding="utf-8")
        data = json.loads(
            raw_text,
            parse_float=_reject_float_constant,
            parse_constant=_reject_float_constant,
        )
    except (OSError, ValueError, json.JSONDecodeError) as exc:
        return _fail_result(
            rel_sp,
            "STATUS_MANIFEST_INVALID_JSON",
            f"Failed to parse {rel_sp}: {exc}",
        )

    if not isinstance(data, dict):
        return _fail_result(rel_sp, "STATUS_MANIFEST_NOT_DICT", "status.json must be a JSON object.")

    if data.get("schema") != STATUS_MANIFEST_SCHEMA:
        return _fail_result(
            rel_sp,
            "STATUS_SCHEMA_MISMATCH",
            f"Expected schema {STATUS_MANIFEST_SCHEMA!r}, got {data.get('schema')!r}.",
            manifest=data,
        )

    exp_id = data.get("experiment_id")
    standing = data.get("standing")
    overall_verdict = data.get("overall_verdict")
    results_path = data.get("results_path")
    results_sha = data.get("results_sha256")
    freeze_path = data.get("freeze_spec_path")
    freeze_sha = data.get("freeze_spec_sha256")
    erratum_path = data.get("erratum_path")
    quarantined = data.get("quarantined")
    ext_priv = data.get("external_private_files")
    caveats = data.get("declared_caveats")
    manifest_sha = data.get("manifest_sha256")

    if not isinstance(exp_id, str) or not exp_id.strip():
        return _fail_result(rel_sp, "INVALID_EXPERIMENT_ID", "experiment_id must be a non-empty string.", manifest=data)
    if standing not in VALID_STANDINGS:
        return _fail_result(rel_sp, "INVALID_STANDING", f"standing {standing!r} not in {VALID_STANDINGS}.", experiment_id=exp_id, manifest=data)
    if overall_verdict not in VALID_OVERALL_VERDICTS:
        return _fail_result(rel_sp, "INVALID_VERDICT", f"overall_verdict {overall_verdict!r} not in {VALID_OVERALL_VERDICTS}.", experiment_id=exp_id, standing=standing, manifest=data)
    if not isinstance(quarantined, bool):
        return _fail_result(rel_sp, "INVALID_QUARANTINED_FLAG", "quarantined must be a strict bool.", experiment_id=exp_id, standing=standing, overall_verdict=overall_verdict, manifest=data)
    if overall_verdict == "QUARANTINED" and not quarantined:
        return _fail_result(rel_sp, "QUARANTINE_FLAG_INCONSISTENT", "overall_verdict='QUARANTINED' requires quarantined=true.", experiment_id=exp_id, standing=standing, overall_verdict=overall_verdict, quarantined=quarantined, manifest=data)
    if not isinstance(results_path, str) or not results_path.strip():
        return _fail_result(rel_sp, "INVALID_RESULTS_PATH", "results_path must be a non-empty string.", experiment_id=exp_id, standing=standing, overall_verdict=overall_verdict, quarantined=quarantined, manifest=data)
    if not _is_sha256_hex(results_sha):
        return _fail_result(rel_sp, "INVALID_RESULTS_SHA256", "results_sha256 must be 64 lowercase hex chars.", experiment_id=exp_id, standing=standing, overall_verdict=overall_verdict, quarantined=quarantined, manifest=data)
    if not isinstance(ext_priv, list) or any(not isinstance(x, str) or not x.strip() for x in ext_priv):
        return _fail_result(rel_sp, "INVALID_EXTERNAL_PRIVATE_FILES", "external_private_files must be a list of non-empty strings.", experiment_id=exp_id, standing=standing, overall_verdict=overall_verdict, quarantined=quarantined, manifest=data)
    if not isinstance(caveats, list) or any(not isinstance(x, str) for x in caveats):
        return _fail_result(rel_sp, "INVALID_DECLARED_CAVEATS", "declared_caveats must be a list of strings.", experiment_id=exp_id, standing=standing, overall_verdict=overall_verdict, quarantined=quarantined, manifest=data)
    if (freeze_path is None) != (freeze_sha is None):
        return _fail_result(rel_sp, "INCONSISTENT_FREEZE_FIELDS", "freeze_spec_path and freeze_spec_sha256 must both be set or both be null.", experiment_id=exp_id, standing=standing, overall_verdict=overall_verdict, quarantined=quarantined, manifest=data)
    if freeze_path is not None and (not isinstance(freeze_path, str) or not freeze_path.strip() or not _is_sha256_hex(freeze_sha)):
        return _fail_result(rel_sp, "INVALID_FREEZE_FIELDS", "freeze_spec_path must be non-empty str and freeze_spec_sha256 must be 64 hex chars.", experiment_id=exp_id, standing=standing, overall_verdict=overall_verdict, quarantined=quarantined, manifest=data)
    if erratum_path is not None and (not isinstance(erratum_path, str) or not erratum_path.strip()):
        return _fail_result(rel_sp, "INVALID_ERRATUM_PATH", "erratum_path must be a non-empty string or null.", experiment_id=exp_id, standing=standing, overall_verdict=overall_verdict, quarantined=quarantined, manifest=data)
    if not _is_sha256_hex(manifest_sha):
        return _fail_result(rel_sp, "INVALID_MANIFEST_DIGEST", "manifest_sha256 must be 64 lowercase hex chars.", experiment_id=exp_id, standing=standing, overall_verdict=overall_verdict, quarantined=quarantined, declared_caveats=caveats, manifest=data)

    expected_manifest_sha = compute_manifest_sha256(data)
    if manifest_sha != expected_manifest_sha:
        return _fail_result(
            rel_sp,
            "MANIFEST_DIGEST_TAMPERED",
            f"manifest_sha256 mismatch: expected {expected_manifest_sha}, got {manifest_sha}.",
            experiment_id=exp_id,
            standing=standing,
            overall_verdict=overall_verdict,
            quarantined=quarantined,
            erratum_path=erratum_path,
            freeze_spec_path=freeze_path,
            declared_caveats=caveats,
            mismatches=(f"{rel_sp}:manifest_sha256_mismatch",),
            manifest=data,
        )

    # Verify results_path & results_sha256
    res_file = _resolve_within_root(root, results_path)
    if res_file is None or not res_file.is_file():
        return _fail_result(
            rel_sp,
            "RESULTS_MISSING",
            f"results_path missing or outside repo_root: {results_path}",
            experiment_id=exp_id,
            standing=standing,
            overall_verdict=overall_verdict,
            quarantined=quarantined,
            erratum_path=erratum_path,
            freeze_spec_path=freeze_path,
            declared_caveats=caveats,
            mismatches=(f"{results_path}:missing",),
            manifest=data,
        )
    actual_res_sha = sha256_file(res_file)
    if actual_res_sha != results_sha:
        return _fail_result(
            rel_sp,
            "RESULTS_SHA256_MISMATCH",
            f"results_sha256 mismatch for {results_path}.",
            experiment_id=exp_id,
            standing=standing,
            overall_verdict=overall_verdict,
            quarantined=quarantined,
            erratum_path=erratum_path,
            freeze_spec_path=freeze_path,
            declared_caveats=caveats,
            mismatches=(f"{results_path}:sha256_mismatch",),
            manifest=data,
        )

    # Fail-closed ERRATUM*.md detection inside the experiment directory
    exp_dir = sp.parent
    dir_errata = sorted(p.resolve() for p in exp_dir.glob("ERRATUM*.md") if p.is_file())
    erratum_present = bool(dir_errata)
    resolved_erratum: Path | None = None
    if erratum_path is not None:
        resolved_erratum = _resolve_within_root(root, erratum_path)
        if resolved_erratum is None or not resolved_erratum.is_file():
            return _fail_result(
                rel_sp,
                "ERRATUM_MISSING",
                f"Declared erratum_path missing or outside repo_root: {erratum_path}",
                experiment_id=exp_id,
                standing=standing,
                overall_verdict=overall_verdict,
                quarantined=quarantined,
                erratum_present=erratum_present,
                erratum_path=erratum_path,
                freeze_spec_path=freeze_path,
                declared_caveats=caveats,
                mismatches=(f"{erratum_path}:missing",),
                manifest=data,
            )
        erratum_present = True

    if dir_errata and (resolved_erratum is None or resolved_erratum not in dir_errata):
        omitted_names = [p.name for p in dir_errata]
        return _fail_result(
            rel_sp,
            "ERRATUM_OMITTED_FROM_MANIFEST",
            f"Experiment directory contains ERRATUM file(s) omitted from manifest: {', '.join(omitted_names)}.",
            experiment_id=exp_id,
            standing=standing,
            overall_verdict=overall_verdict,
            quarantined=quarantined,
            erratum_present=True,
            erratum_path=erratum_path,
            freeze_spec_path=freeze_path,
            declared_caveats=caveats,
            mismatches=tuple(f"{name}:omitted_from_manifest" for name in omitted_names),
            manifest=data,
        )

    # Verify freeze_spec_path & internal SHA-256 locks
    freeze_files_verified = 0
    ext_skipped: list[str] = []
    if freeze_path is not None:
        fr_file = _resolve_within_root(root, freeze_path)
        if fr_file is None or not fr_file.is_file():
            return _fail_result(
                rel_sp,
                "FREEZE_SPEC_MISSING",
                f"freeze_spec_path missing or outside repo_root: {freeze_path}",
                experiment_id=exp_id,
                standing=standing,
                overall_verdict=overall_verdict,
                quarantined=quarantined,
                erratum_present=erratum_present,
                erratum_path=erratum_path,
                freeze_spec_path=freeze_path,
                declared_caveats=caveats,
                mismatches=(f"{freeze_path}:missing",),
                manifest=data,
            )
        actual_fr_sha = sha256_file(fr_file)
        if actual_fr_sha != freeze_sha:
            return _fail_result(
                rel_sp,
                "FREEZE_SPEC_SHA256_MISMATCH",
                f"freeze_spec_sha256 mismatch for {freeze_path}.",
                experiment_id=exp_id,
                standing=standing,
                overall_verdict=overall_verdict,
                quarantined=quarantined,
                erratum_present=erratum_present,
                erratum_path=erratum_path,
                freeze_spec_path=freeze_path,
                declared_caveats=caveats,
                mismatches=(f"{freeze_path}:sha256_mismatch",),
                manifest=data,
            )
        declared_private = frozenset(p.strip() for p in ext_priv)
        verified_n, skipped_list, fr_mismatches = _verify_freeze_spec_locks(
            fr_file, root, declared_private
        )
        freeze_files_verified = verified_n
        ext_skipped = skipped_list
        if fr_mismatches:
            return _fail_result(
                rel_sp,
                "FREEZE_LOCK_VERIFICATION_FAILED",
                f"Freeze-spec lock verification failed: {', '.join(fr_mismatches[:5])}.",
                experiment_id=exp_id,
                standing=standing,
                overall_verdict=overall_verdict,
                quarantined=quarantined,
                erratum_present=erratum_present,
                erratum_path=erratum_path,
                freeze_spec_path=freeze_path,
                freeze_files_verified=freeze_files_verified,
                external_private_files_skipped=ext_skipped,
                declared_caveats=caveats,
                mismatches=fr_mismatches,
                manifest=data,
            )

    return StatusVerificationResult(
        valid=True,
        reason_code="OK",
        status_path=rel_sp,
        experiment_id=exp_id,
        standing=standing,
        overall_verdict=overall_verdict,
        quarantined=quarantined,
        erratum_present=erratum_present,
        erratum_path=erratum_path,
        freeze_spec_path=freeze_path,
        freeze_files_verified=freeze_files_verified,
        external_private_files_skipped=tuple(ext_skipped),
        declared_caveats=tuple(caveats),
        mismatches=(),
        detail=(
            f"Verified manifest {exp_id} ({standing}, {overall_verdict}); "
            f"{freeze_files_verified} freeze lock(s) verified"
            + (f", {len(ext_skipped)} declared private skipped" if ext_skipped else "")
            + "."
        ),
        manifest=data,
    )
